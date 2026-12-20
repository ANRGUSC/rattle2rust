// Host side of the sketch ABI. All storage is in memory, reset on each boot.
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <memory>
#include <string>
#include <vector>
using byte = unsigned char;
using u = uint32_t;
using std::string;
using std::vector;
constexpr u CARD_NONE=0, CARD_MMC=1, CARD_SD=2, CARD_SDHC=3;
constexpr u FILE_WRITE=1, FILE_APPEND=2, WL_CONNECTED=3;
static u mode, tick, waits, nextHandle, blocks;
static std::map<u,string> names;
static u tag(const char *s) {
  u v=2166136261U;
  for(const unsigned char *p=(const unsigned char*)s;*p;++p) v=(v^*p)*16777619U;
  assert(!names.count(v)||names.at(v)==s);
  names[v]=s;
  return v;
}
static u number(const char *s) {return tag(s);}
template<class T> static u number(T v) {
  assert(uint64_t(v)<=UINT_MAX);
  return u(v);
}
static u op(u n,u a=0,u b=0,u r=0) {
  std::printf(" %u %u %u %u",n,a,b,r);
  return r;
}
struct Port {
  void begin(u b) {op(901,b);}
  template<class T> void print(T x) {op(902,number(x));}
  template<class T> void println(T x) {op(903,number(x));}
  void println() {println("");}
  template<class... A> void printf(const char *fmt,A... vals) {
    op(904,tag(fmt),sizeof...(vals));
    (op(905,number(vals)),...);
  }
  void write(byte x) {op(906,x);}
  void setDebugOutput(bool b) {op(907,b);}
} Serial;
u millis(){tick+=7;return op(908,0,0,tick);}
void delay(u ms) {tick+=ms; op(909,ms);}
struct Wireless {
  void begin(const char *n,const char *p) {op(910,tag(n),tag(p));}
  u status() {return op(911,0,0,waits++<mode%3?0:WL_CONNECTED);}
  u localIP(){return op(912,0,0,0xc0000201);}
} WiFi;
void configTime(u utc,u dst,const char *a,const char *b,const char *c){
  op(913,utc,dst);op(914,tag(a),tag(b));op(915,tag(c));
}
bool getLocalTime(struct tm *t,u wait) {
  *t={};t->tm_year=op(916,wait,0,123+mode);t->tm_mday=1;return true;
}
static struct tm *fixtureTime(time_t *when){
  static struct tm t; t={};t.tm_year=op(917,number(*when),0,124+mode); t.tm_mday=1;
  return &t;
}

struct Node {bool dir;string data;};
static std::map<string,Node> nodes;
static string parent(const string &path){
  auto n=path.rfind('/');
  return n==string::npos?"":(n?path.substr(0,n):"/");
}
// Copies share the same last-close event. Only regular streams own a lease.
struct Lease {
  u id;
  ~Lease(){if(id)op(948,id);}
};
struct File {
  std::shared_ptr<Lease> lease;

  u h=0;
  string key;
  vector<string> contents;
  size_t pos=0;
  File()=default;
  File(string name): h(++nextHandle), key(name) {
    assert(nodes.count(key));
    for(const auto &[p,node]:nodes)
      if(p!=key && parent(p)==key) contents.push_back(p);
  }
  explicit operator bool()const{return h!=0;}
  Node &node(){assert(h);return nodes.at(key);}
  bool isDirectory(){return op(930,h,0,node().dir);}
  File openNextFile(){
    assert(node().dir);File f;
    if(pos<contents.size()) f=File(contents[pos++]);
    op(931,h,0,f.h);return f;
  }
  const char *name(){auto p=key.c_str()+key.rfind('/')+1;op(932,h,0,tag(p));return p;}
  const char *path(){op(933,h,0,tag(key.c_str()));return key.c_str();}
  u size(){return op(934,h,0,number(node().data.size()));}
  time_t getLastWrite(){return op(935,h,0,1000+h);}
  void close(){op(936,h);if(lease)lease->id=0;h=0;}
  u available(){return op(937,h,0,number(node().data.size()-pos));}
  byte read(){return op(938,h,0,byte(node().data.at(pos++)));}
  u print(const char *msg) {
    if(mode!=5)node().data+=msg;
    return op(939,h,tag(msg),mode==5?0:number(strlen(msg)));
  }
  size_t read(byte *buf,size_t len){
    assert(len<=512 && key=="/test.txt");
    size_t n=std::min(len,node().data.size()-pos);
    memcpy(buf,node().data.data()+pos,n);pos+=n;
    return op(940,h,number(len),number(n));
  }
  size_t write(const byte *buf,size_t len){
    assert(len==512 && key=="/test.txt");
    for(size_t i=0;i<len;++i)assert(buf[i]==0);
    if(mode==5 && blocks++>1)return op(941,h,number(len),0);
    node().data.append((const char*)buf,len);
    return op(941,h,number(len),number(len));
  }
};
namespace fs {
struct FS {
  u id;
  bool begin(bool flag=false){return op(920,id,flag,mode!=1);}
  bool begin(const char *mount,bool flag) {
    op(928,tag(mount));return begin(flag);
  }
  void format(){op(921,id);nodes={{"/",{true,""}}};}
  u cardType(){return op(922,id,0,mode==2?0:mode==3?1:mode==4?2:mode==6?4:3);}
  uint64_t cardSize(){return op(923,id,0,33554432);}
  u totalBytes(){return op(924,id,0,16777216);}
  u used() {u n=0;for(auto &[p,x]:nodes)n+=x.data.size();return n;}
  u usedBytes(){return op(925,id,0,used());}
  u freeBytes(){return op(926,id,0,16777216-used());}
  File open(const char *path,u how=0) {
    string k=path;
    File f;
    if(mode!=3 && !(mode==6 && how)) {
      if(how && nodes.count(parent(k)) && nodes.at(parent(k)).dir
          && (!nodes.count(k)||!nodes.at(k).dir)){
        if(how==FILE_WRITE||!nodes.count(k))nodes[k]={false,""};
      }
      if(nodes.count(k))f=File(k);
    }
    if(f.h && !f.node().dir) {
      f.lease=std::make_shared<Lease>();
      f.lease->id=f.h;
    }
    op(942,tag(path),how,f.h);
    return f;
  }
  bool mkdir(const char *path){
    string p=parent(path);
    bool b=mode!=4 && nodes.count(p) && nodes.at(p).dir && !nodes.count(path);
    if(b)nodes[path]={true,""};
    return op(943,tag(path),0,b);
  }
  bool rmdir(const char *path){
    bool b=nodes.count(path)&&nodes.at(path).dir&&string(path)!="/";
    for(auto &[k,node]:nodes)if(parent(k)==path)b=false;
    if(b)nodes.erase(path);
    return op(944,tag(path),0,b);
  }
  bool remove(const char *path){
    bool b=mode!=4 && nodes.count(path)&&!nodes.at(path).dir;
    if(b)nodes.erase(path);
    return op(945,tag(path),0,b);
  }
  bool rename(const char *from,const char *to){
    bool b=mode!=4 && nodes.count(from)&&!nodes.at(from).dir;
    if(b){nodes[to]=nodes.at(from);nodes.erase(from);}
    return op(946,tag(from),tag(to),b);
  }
  bool exists(const char *p){return op(947,tag(p),0,nodes.count(p));}
};
}
fs::FS SPIFFS{1},LittleFS{2},SD{3},SD_MMC{4},FFat{5};
#define timezone fixtureTimezone
#define localtime fixtureTime
#include "source.ino"
int main(){
#ifdef EMPTY_VOLUME
 for(mode=7;mode<8;++mode){
   nodes={{"/",{true,""}}};
#else
 for(mode=0;mode<7;++mode){
   nodes={{"/",{true,""}},{"/data",{true,""}},{"/data/bin",{true,""}},
          {"/data/bin/sample",{false,"x"}},{"/seed",{false,"demo"}},
          {"/test.txt",{false,string(1025,'\0')}}};
#endif
   tick=mode==5?UINT_MAX-23:0;nextHandle=0;waits=0;blocks=0;
   setup(); puts("");
   loop(); puts("");
   loop(); puts("");
#ifdef EMPTY_VOLUME
   for(const auto &[p,x]:nodes){
     if(p=="/")continue;
     u hash=2166136261U;
     for(unsigned char c:x.data)hash=(hash^c)*16777619U;
     std::fprintf(stderr,"FILE %s %u %u %u\n",p.c_str(),unsigned(x.dir),number(x.data.size()),hash);
   }
#endif
 }
}

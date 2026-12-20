// This test image formats only a disposable partition labelled r2rscratch.
// The same firmware executes from an erased flash copy on each emulator run.
#include "esp_littlefs.h"
#include "esp_system.h"
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include "literals.h"

typedef uint32_t u;
#define VOLUME "/data"
#define LABEL "r2rscratch"
#define REQUIRE(e) do { if (!(e)) { printf("FAIL %d\n", __LINE__); abort(); } } while (0)
typedef struct {
    char path[112];
    FILE *stream;
    DIR *dir;
    bool directory;
} Handle;
static Handle handles[80];
static u allocated, ticks, waits, written, received, state[128];
static unsigned char block[512];
static bool mounted;
extern void r2r_event(u *, u, u);

static u hash_bytes(u hash, const unsigned char *p, size_t n) {
    for (size_t j = 0; j < n; ++j) hash = (hash ^ p[j]) * 16777619u;
    return hash;
}
static u tag(const char *s) {
    return hash_bytes(2166136261u, (const unsigned char *)s, strlen(s));
}
static const char *literal(u id) {
    for (size_t i = 0; i < sizeof(strings) / sizeof(strings[0]); ++i)
        if (id == tag(strings[i])) return strings[i];
    printf("unknown literal %lu\n", (unsigned long)id);
    abort();
}
static void full(char *dst, const char *key) {
    REQUIRE(*key == '/' && !strstr(key, ".."));
    REQUIRE(snprintf(dst, 112, VOLUME "%s", key) < 112);
}
static void mount_volume(bool fresh) {
    esp_vfs_littlefs_conf_t config = {
        .base_path = VOLUME, .partition_label = LABEL,
        .format_if_mount_failed = fresh,
    };
    ESP_ERROR_CHECK(esp_vfs_littlefs_register(&config));
    mounted = true;
}
static u inventory(const char *path, bool report) {
    DIR *d = opendir(path);
    REQUIRE(d);
    struct dirent *e;
    u total = 0;
    while ((e = readdir(d))) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        char item[112];
        REQUIRE(snprintf(item, sizeof item, "%s/%s", path, e->d_name) < sizeof item);
        struct stat st;
        REQUIRE(!stat(item, &st));
        bool dir = S_ISDIR(st.st_mode);
        u n = dir ? 0 : st.st_size;
        total += dir ? inventory(item, report) : n;
        if (report) {
            u hash = 2166136261u;
            if (!dir) {
                FILE *f = fopen(item, "rb");
                REQUIRE(f);
                size_t len;
                while ((len = fread(block, 1, sizeof block, f))) hash = hash_bytes(hash, block, len);
                REQUIRE(!ferror(f) && !fclose(f));
            }
            printf("FILE %s %u %lu %lu\n", item + strlen(VOLUME), (unsigned)dir,
                   (unsigned long)n, (unsigned long)hash);
        }
    }
    REQUIRE(!closedir(d));
    return total;
}

static u open_handle(const char *key, u mode, bool metadata) {
    REQUIRE(allocated + 1 < sizeof handles / sizeof handles[0]);
    Handle *h = &handles[allocated + 1];
    full(h->path, key);
    struct stat st;
    h->directory = !stat(h->path, &st) && S_ISDIR(st.st_mode);
    if (!metadata) {
        if (h->directory) {
            h->dir = opendir(h->path);
            if (!h->dir) return 0;
        } else {
            h->stream = fopen(h->path, mode == 0 ? "rb" : mode == 1 ? "wb" : "ab");
            if (!h->stream) return 0;
        }
    }
    return ++allocated;
}
static u next_file(Handle *h) {
    REQUIRE(h->dir);
    struct dirent *e;
    while ((e = readdir(h->dir))) {
        if (!strcmp(e->d_name,".") || !strcmp(e->d_name,"..")) continue;
        const char *name = h->path + strlen(VOLUME);
        char p[112];
        REQUIRE(snprintf(p, sizeof p, "%s/%s", !strcmp(name,"/") ? "" : name,
                         e->d_name) < sizeof p);
        return open_handle(p, 0, true);
    }
    REQUIRE(!closedir(h->dir));
    h->dir = NULL;
    return 0;
}
static u service(u op, u a, u b) {
    Handle *h = NULL;
    if ((op >= 930 && op <= 941) || op == 948) {
        REQUIRE(a && a <= allocated);
        h = &handles[a];
    }
    struct stat st;
    char path[112], to[112];
    if (op >= 943 && op <= 947) {
        if (!*literal(a)) return 0;
        full(path, literal(a));
    }
    switch (op) {
    // Console output and the deterministic clock, card and network profile.
    case 901: case 902: case 903: case 904: case 905: case 906: case 907:
    case 910: case 913: case 914: case 915: case 928: return 0;
    case 908: ticks += 7; return ticks;
    case 909: ticks += a; return 0;
    case 911: return waits++ ? 3 : 0;
    case 912: return 0xc0000201;
    case 916: return 130;
    case 917: return 131;
    case 920: if (!mounted) mount_volume(true); return 1;
    case 921: if (!mounted) mount_volume(true);
              ESP_ERROR_CHECK(esp_littlefs_format(LABEL)); return 0;
    case 922: return 3;
    case 923: return 33554432;
    case 924: return 16777216;
    case 925: return inventory(VOLUME, false);
    case 926: return 16777216 - inventory(VOLUME, false);
    case 930: return h->directory;
    case 931: return next_file(h);
    case 932: return tag(strrchr(h->path, '/')+1);
    case 933: return tag(h->path + strlen(VOLUME));
    case 934: REQUIRE(!stat(h->path, &st)); return st.st_size;
    case 935: return 1000+a;
    case 948: // last owner left scope
    case 936: REQUIRE(h->stream && !fclose(h->stream)); h->stream = NULL; return 0;
    case 937: REQUIRE(h->stream && !stat(h->path, &st)); return st.st_size - ftell(h->stream);
    case 938: REQUIRE(h->stream); return (u)fgetc(h->stream);
    case 939: REQUIRE(h->stream); return fwrite(literal(b),1,strlen(literal(b)),h->stream);
    case 940: {
        REQUIRE(h->stream && b <= sizeof block);
        size_t n = fread(block,1,b,h->stream);
        received += n;
        for (size_t i = 0; i < n; ++i) REQUIRE(block[i] == 0);
        return n;
    }
    case 941: {
        REQUIRE(h->stream && b == sizeof block);
        size_t n = fwrite(block,1,b,h->stream);
        written += n;
        return n;
    }
    case 942: return open_handle(literal(a), b, false);
    case 943: return mkdir(path, 0777) == 0;
    case 944: return rmdir(path) == 0;
    case 945: return unlink(path) == 0;
    case 946: full(to, literal(b)); return rename(path, to) == 0;
    case 947: return stat(path,&st) == 0;
    default: abort();
    }
}
u r2r_device(u op,u a,u b) {
    u result = service(op,a,b);
    printf("OBS %lu %lu %lu %lu\n",(unsigned long)op,(unsigned long)a,
           (unsigned long)b,(unsigned long)result);
    return result;
}
static void trial(void *unused) {
    printf("STORAGE %s\n",R2R_ID);
    r2r_event(state,0,0);
    r2r_event(state,1,0);
    r2r_event(state,1,0);
    for (size_t i = 0; i < 128; ++i) REQUIRE(!state[i]);
    for (size_t i = 1; i <= allocated; ++i) REQUIRE(!handles[i].stream && !handles[i].dir);
    ESP_ERROR_CHECK(esp_vfs_littlefs_unregister(LABEL));
    mount_volume(false);
    inventory(VOLUME,true);
    ESP_ERROR_CHECK(esp_vfs_littlefs_unregister(LABEL));
    printf("APP done %lu %lu\n",(unsigned long)written,(unsigned long)received);
    vTaskDelete(NULL);
}
void app_main(void) {
    REQUIRE(xTaskCreate(trial, "storage", 24576, NULL, 5, NULL)==pdPASS);
}

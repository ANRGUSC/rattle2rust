#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <tuple>
#include <vector>
using u = uint32_t;
using std::min;
using Trace = std::vector<std::tuple<u, u, u>>;
Trace orig, port;
void ledcAttachChannel(u pin, u freq, u bits, u chan) {
  assert(bits == 8 && chan == 0);
  orig.emplace_back(612, pin, freq);
}
void ledcAttach(u pin, u freq, u bits) {
  assert(bits == 12);
  orig.emplace_back(613, pin, freq);
}
void ledcWrite(u p, u d) { orig.emplace_back(614, p, d); }
void ledcWriteChannel(u p, u d) { orig.emplace_back(615, p, d); }
void sigmaDeltaAttach(u p, u f) { orig.emplace_back(619, p, f); }
void sigmaDeltaWrite(u p, u d) { orig.emplace_back(620, p, d); }
void delay(u d) { orig.emplace_back(2, d, 0); }
#include "source.ino"
extern "C" void dispatch(u *, u, u);
extern "C" u io(u op, u a, u b) {
  port.emplace_back(op, a, b);
  return 0;
}
int main() {
  std::array<u, 128> s{};
  setup();
  dispatch(s.data(), 0, 0);
  assert(orig == port);
  std::set<std::pair<u, u>> visited;
  const u period = DELTA ? 256 : 102;
  for (u i = 0; i <= period; i++) {
    if (i < period)
      assert(visited.emplace(s[0], s[1]).second);
    else
      assert(!s[0] && !s[1]);
    orig.clear();
    port.clear();
    loop();
    dispatch(s.data(), 1, 0);
    assert(orig.size() == 2 && orig == port);
#if !DELTA
    assert(u(brightness) == s[0] && fadeAmount == (s[1] ? -5 : 5));
#endif
    printf("%u %u %u\n", std::get<2>(orig[0]), s[0], s[1]);
  }
}

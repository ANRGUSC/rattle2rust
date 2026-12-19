using uint8_t=unsigned char;
using uint16_t=unsigned short;
using uint32_t=unsigned;
using int32_t=int;
using uint64_t=unsigned long long;
using fract8=uint8_t;
using accum88=uint16_t;
using byte=uint8_t;
#define F(id) extern "C" unsigned ref_##id(unsigned x,unsigned y,unsigned z)
#define LIB8STATIC static inline
#define LIB8STATIC_ALWAYS_INLINE static inline
#define SCALE8_C 1
#define FASTLED_SCALE8_FIXED 1
@scale:30@
@scale:112@
@lerp@
@ease@
@triangle@
@square@
static unsigned now;
#define GET_MILLIS() now
@beat@
@dim@
@bright@
F(lerp){return lerp8by8(x,y,z);}
F(ease){return ease8InOutQuad(x);}
F(triangle){return triwave8(x);}
F(square){return squarewave8(x,y);}
F(beat){now=x;return beat88(z,y);}
F(dim){return dim8_video(x);}
F(bright){return brighten8_raw(x);}
@calibrate@
F(calibrate){return map(x&1023,0,1023,0,255);}
#define MIN_PULSE_WIDTH 544
#define SERVO_MIN() 544
#define SERVO_MAX() 2400
#define MAX_SERVOS 1
#define TRIM_DURATION 2
#define usToTicks(t) ((t)*2)
#define cli() ((void)0)
static uint8_t SREG;
static struct {uint16_t ticks;} servos[1];
namespace Angle {
struct Servo {int us; void write(int);void writeMicroseconds(int t){us=t;}};
@servo_angle@
F(servo_angle){Servo s{};s.write(x);return s.us;}
}
struct Servo {byte servoIndex; int us; void writeMicroseconds(int); int read();int readMicroseconds(){return us;}};
@servo_ticks@
@servo_read@
F(servo_ticks){Servo s{};s.writeMicroseconds(x);return servos[0].ticks;}
F(servo_read){Servo s{0,int(x)};return s.read();}
enum adc_gain{unity};
static int adc_gain_invert(adc_gain,int*){return 0;}
@adc_mv@
F(adc_mv){int v=x&4095;adc_raw_to_millivolts(y&65535,unity,12,&v);return v;}
struct device {};
#define USEC_PER_SEC 1000000
#define ERANGE 34
#define u64_mul_overflow __builtin_mul_overflow
static int pwm_get_cycles_per_sec(const device*,unsigned,uint64_t* p){*p=16000000;return 0;}
@pwm_us@
F(pwm_us){uint64_t v;pwm_cycles_to_usec(nullptr,0,x,&v);return v;}

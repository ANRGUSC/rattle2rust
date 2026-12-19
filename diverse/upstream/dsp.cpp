#define __QSUB8(x,y) __SSAT((x)-(y),8)
using q7_t = signed char;
using q15_t = short;
using q31_t = int;
using q63_t = long long;
using int8_t = q7_t;
using uint8_t = unsigned char;
using uint16_t = unsigned short;
using uint32_t = unsigned;
using int32_t = int;
#define ARM_DSP_ATTRIBUTE static inline __attribute__((always_inline))
#define __STATIC_FORCEINLINE ARM_DSP_ATTRIBUTE
#define __QADD(a,b) ((a)+(b))
#define __QSUB(a,b) ((a)-(b))
#define __SSAT(a,n) __builtin_elementwise_min(__builtin_elementwise_max((int)(a),-(1<<((n)-1))),(1<<((n)-1))-1)
struct arm_fir_instance_q7 { unsigned numTaps; q7_t *pState,*pCoeffs; };
struct arm_pid_instance_q15 {q15_t A0,A1,A2,state[3];};
#define F(id) extern "C" unsigned ref_##id(unsigned x,unsigned y,unsigned z)
#define LANES q7_t a[]={q7_t(x),q7_t(x>>8),q7_t(x>>16),q7_t(x>>24)},b[]={q7_t(y),q7_t(y>>8)},o[3]; int acc; unsigned i; q15_t h[]={q15_t(x),q15_t(x>>16)},v;
@abs@
F(abs) { LANES  arm_abs_q7(a,o,1); return uint8_t(o[0]); }
@add@
F(add) { LANES  arm_add_q7(a,b,o,1); return uint8_t(o[0]); }
@sub@
F(sub) { LANES  arm_sub_q7(a,b,o,1); return uint8_t(o[0]); }
@mul@
F(mul) { LANES  arm_mult_q7(a,b,o,1); return uint8_t(o[0]); }
@shift@
F(shift) { LANES  arm_shift_q7(a,2,o,1); return uint8_t(o[0]); }
@scale@
F(scale) { LANES  arm_scale_q7(a,b[0],-1,o,1); return uint8_t(o[0]); }
@dot@
F(dot) { LANES  arm_dot_prod_q7(a,b,2,&acc); return acc; }
@mean@
F(mean) { LANES  arm_mean_q7(a,4,o); return uint8_t(o[0]); }
@power@
F(power) { LANES  arm_power_q7(a,3,&acc); return acc; }
@minidx@
F(minidx) { LANES  arm_min_q7(a,3,o,&i); return i; }
@maxval@
F(maxval) { LANES  arm_max_q7(a,3,o,&i); return uint8_t(o[0]); }
@absmax@
F(absmax) { LANES  arm_absmax_q7(a,3,o,&i); return uint8_t(o[0]); }
@absmin@
F(absmin) { LANES  arm_absmin_q7(a,3,o,&i); return i; }
@fir@
F(fir) { LANES q7_t mem[3]={a[0],0,0}; arm_fir_instance_q7 s{2,mem,b}; arm_fir_q7(&s,a+1,o,1); return uint8_t(o[0]); }
@conv@
F(conv) { LANES  arm_conv_q7(a,2,b,2,o); return uint8_t(o[0])|(uint8_t(o[1])<<8)|(uint8_t(o[2])<<16); }
@corr@
F(corr) { LANES  arm_correlate_q7(a,2,b,2,o); return uint8_t(o[0])|(uint8_t(o[1])<<8)|(uint8_t(o[2])<<16); }
@mag@
F(mag) { LANES  arm_cmplx_mag_squared_q15(h,&v,1); return uint16_t(v); }
@quant@
F(quant) { LANES  arm_q15_to_q7(h,o,2); return uint8_t(o[0])|(uint8_t(o[1])<<8); }
@pid@
@park@
@inverse@
F(pid){arm_pid_instance_q15 s{16384,-8192,4096,{q15_t(x>>16),q15_t(y),q15_t(y>>16)}};return uint16_t(arm_pid_q15(&s,q15_t(x)));}
F(park){int p,q;arm_park_q31(x,y,&p,&q,1<<30,1<<30);return p;}
F(inverse){int p,q;arm_inv_park_q31(x,y,&p,&q,1<<30,1<<30);return p;}

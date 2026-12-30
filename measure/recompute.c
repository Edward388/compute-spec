/* CPU, one thread: time of one ordinary output (bf16 inputs, fp32 accumulation) and of one output computed again so that the answer is certain.
   again: products of two bf16 numbers are exact in fp64; sum in fp64 with the bound 2 L 2^-53 sum|p|; if the interval does not settle the rounding, exact sum in a 640-bit integer.
   Inputs as fp32 arrays holding bf16 values (as after unpacking), rows and columns contiguous. Undecided outputs are scattered: row and column picked at random. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static uint64_t S=88172645463325252ull;static uint64_t rn(){S^=S<<13;S^=S>>7;S^=S<<17;return S;}
static double r8(double x){int e;double m=frexp(x,&e);return ldexp(nearbyint(ldexp(m,8)),e-8);}
__attribute__((noinline)) float plain(const float*x,const float*w,int L){float s=0;
#pragma GCC ivdep
 for(int i=0;i<L;i++)s+=x[i]*w[i];return s;}
__attribute__((noinline)) double dsum(const float*x,const float*w,int L,double*a){double s=0,b=0;for(int i=0;i<L;i++){double p=(double)x[i]*w[i];s+=p;b+=fabs(p);}*a=b;return s;}
__attribute__((noinline)) double exact(const float*x,const float*w,int L){ /* signed limbs of 32 bits in int64, grid 2^-300 */
 int64_t a[24]={0};for(int i=0;i<L;i++){double p=(double)x[i]*w[i];if(p==0)continue;int e;int64_t m=(int64_t)ldexp(frexp(p,&e),16);int k=e-16+300;if(k<0||k>620)abort();__int128 v=(__int128)m<<(k&31);k>>=5;
  int64_t s=v<0?-1:1;unsigned __int128 u=v<0?-v:v;a[k]+=s*(int64_t)(uint32_t)u;a[k+1]+=s*(int64_t)(uint32_t)(u>>32);}
 int64_t c=0;for(int i=0;i<23;i++){a[i]+=c;c=a[i]>>32;a[i]&=0xffffffffll;}a[23]+=c;int neg=a[23]<0;if(neg){int64_t b=1;for(int i=0;i<23;i++){a[i]=(~a[i]&0xffffffffll)+b;b=a[i]>>32;a[i]&=0xffffffffll;}a[23]=~a[23]+b;}
 int t=23;while(t>0&&!a[t])t--;/* top three limbs, sticky into the last bit */
 long double v=0;int st=0;for(int i=0;i<t-1;i++)st|=a[i]!=0;v=(long double)a[t]*4294967296.0L+(t?a[t-1]:0);int e;long double m=frexpl(v,&e);int64_t q=(int64_t)floorl(ldexpl(m,40));st|=ldexpl(m,40)!=(long double)q;q=q*2+st;
 double r=v==0?0:ldexp(r8((double)q),e-41+32*(t-1)-300);return neg?-r:r;}
int main(int c,char**v){int L=atoi(v[1]),R=512,C=512,N=20000;float*X=aligned_alloc(64,4l*R*L),*Y=aligned_alloc(64,4l*C*L);
 for(long i=0;i<(long)R*L;i++){X[i]=ldexpf((float)(128+rn()%128),-7-(int)(rn()%12));if(rn()&1)X[i]=-X[i];}for(long i=0;i<(long)C*L;i++){Y[i]=ldexpf((float)(128+rn()%128),-7-(int)(rn()%12));if(rn()&1)Y[i]=-Y[i];}
 int*I=malloc(4*N),*J=malloc(4*N);for(int i=0;i<N;i++){I[i]=rn()%R;J[i]=rn()%C;}volatile double k=0;double best[4]={1e9,1e9,1e9,1e9};long more=0,wrong=0;
 for(int rep=0;rep<7;rep++){double t=now();for(int i=0;i<128;i++)for(int j=0;j<C;j++)k+=plain(X+(long)i*L,Y+(long)j*L,L);t=(now()-t)/(128.0*C);if(t<best[0])best[0]=t;
  t=now();for(int i=0;i<N;i++)k+=plain(X+(long)I[i]*L,Y+(long)J[i]*L,L);t=(now()-t)/N;if(t<best[1])best[1]=t;
  more=0;t=now();for(int i=0;i<N;i++){double a,s=dsum(X+(long)I[i]*L,Y+(long)J[i]*L,L,&a),b=2.0*L*0x1p-53*a,lo=r8(s-b),hi=r8(s+b);if(lo!=hi){more++;lo=exact(X+(long)I[i]*L,Y+(long)J[i]*L,L);}k+=lo;}t=(now()-t)/N;if(t<best[2])best[2]=t;
  t=now();for(int i=0;i<2000;i++)k+=exact(X+(long)I[i]*L,Y+(long)J[i]*L,L);t=(now()-t)/2000;if(t<best[3])best[3]=t;}
 for(int i=0;i<N;i++){double a,s=dsum(X+(long)I[i]*L,Y+(long)J[i]*L,L,&a),b=2.0*L*0x1p-53*a,lo=r8(s-b),hi=r8(s+b);if(lo==hi&&lo!=exact(X+(long)I[i]*L,Y+(long)J[i]*L,L))wrong++;}
 printf("CPU L %d | ns per output: ordinary fp32 %.1f, same scattered %.1f, computed again %.1f, always 640-bit exact %.1f | ratio again/ordinary %.2f, exact/ordinary %.2f | not settled by fp64 %ld of %d, wrong against exact %ld\n",L,1e9*best[0],1e9*best[1],1e9*best[2],1e9*best[3],best[2]/best[0],best[3]/best[0],more,N,wrong);}

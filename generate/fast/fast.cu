#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
static __device__ __forceinline__ double FP(W a) { union { W u; double d; } c; c.u = a; return c.d; }
static __device__ __forceinline__ W BITS(double a) { union { W u; double d; } c; c.d = a; return c.u; }
static __device__ __forceinline__ double ABS(double a) { return FP(BITS(a) & 0x7fffffffffffffffull); }
static __device__ __forceinline__ double UP(uint16_t a) { union { uint32_t u; float f; } c; c.u = (uint32_t)a << 16; return (double)c.f; }
#define SYNC __syncthreads()
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint16_t answer ( const uint16_t *restrict x , const uint16_t *restrict y , W n ) {
  W w [ 18ull ] = {0} ;
  W v [ 31ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( ( v[0] >> 7ull ) & 255ull ) ;
    v[3] = ( ( v[1] >> 7ull ) & 255ull ) ;
    v[4] = ( ( v[0] & 127ull ) + ( v[2] != 0ull ? 128ull : 0ull ) ) ;
    v[5] = ( ( v[1] & 127ull ) + ( v[3] != 0ull ? 128ull : 0ull ) ) ;
    v[6] = ( ( ( v[2] != 0ull ? v[2] : 1ull ) + ( v[3] != 0ull ? v[3] : 1ull ) ) - 2ull ) ;
    v[7] = ( ( v[0] ^ v[1] ) >> 15ull ) ;
    v[8] = ( ( v[2] == 255ull ? 1ull : 0ull ) | ( v[3] == 255ull ? 1ull : 0ull ) ) ;
    v[10] = ( v[10] | ( v[8] & ( ( ( ( ( v[2] == 255ull ? 1ull : 0ull ) & ( 128ull < v[4] ? 1ull : 0ull ) ) | ( ( v[3] == 255ull ? 1ull : 0ull ) & ( 128ull < v[5] ? 1ull : 0ull ) ) ) | ( v[4] == 0ull ? 1ull : 0ull ) ) | ( v[5] == 0ull ? 1ull : 0ull ) ) ) ) ;
    v[11] = ( v[11] | ( v[8] & ( v[7] ^ 1ull ) ) ) ;
    v[12] = ( v[12] | ( v[8] & v[7] ) ) ;
    v[9] = ( ( v[6] & 31ull ) < 64ull ? ( ( v[8] != 0ull ? 0ull : ( v[4] * v[5] ) ) << ( v[6] & 31ull ) ) : 0ull ) ;
    if ( ( ( v[6] >> 5ull ) + 0ull ) < 18ull ) {
      w [ ( ( v[6] >> 5ull ) + 0ull ) ] = ( v[7] != 0ull ? ( ( ( ( v[6] >> 5ull ) + 0ull ) < 18ull ? w [ ( ( v[6] >> 5ull ) + 0ull ) ] : 0ull ) - ( ( v[9] >> 0ull ) & 4294967295ull ) ) : ( ( ( ( v[6] >> 5ull ) + 0ull ) < 18ull ? w [ ( ( v[6] >> 5ull ) + 0ull ) ] : 0ull ) + ( ( v[9] >> 0ull ) & 4294967295ull ) ) ) ;
      }
    if ( ( ( v[6] >> 5ull ) + 1ull ) < 18ull ) {
      w [ ( ( v[6] >> 5ull ) + 1ull ) ] = ( v[7] != 0ull ? ( ( ( ( v[6] >> 5ull ) + 1ull ) < 18ull ? w [ ( ( v[6] >> 5ull ) + 1ull ) ] : 0ull ) - ( ( v[9] >> 32ull ) & 4294967295ull ) ) : ( ( ( ( v[6] >> 5ull ) + 1ull ) < 18ull ? w [ ( ( v[6] >> 5ull ) + 1ull ) ] : 0ull ) + ( ( v[9] >> 32ull ) & 4294967295ull ) ) ) ;
      }
    }
  v[14] = 0ull ;
  v[15] = 0ull ;
  for ( W j = 0ull ; j < 18ull ; j ++ ) {
    v[13] = j ;
    v[16] = ( ( ( ( v[13] < 18ull ? w [ v[13] ] : 0ull ) ^ v[15] ) - v[15] ) + v[14] ) ;
    v[17] = ( v[16] & 4294967295ull ) ;
    v[14] = ( ( ( v[16] + 9223372036854775808ull ) >> 32ull ) - 2147483648ull ) ;
    }
  v[15] = v[14] ;
  v[14] = 0ull ;
  for ( W j = 0ull ; j < 18ull ; j ++ ) {
    v[13] = j ;
    v[16] = ( ( ( ( v[13] < 18ull ? w [ v[13] ] : 0ull ) ^ v[15] ) - v[15] ) + v[14] ) ;
    v[17] = ( v[16] & 4294967295ull ) ;
    v[14] = ( ( ( v[16] + 9223372036854775808ull ) >> 32ull ) - 2147483648ull ) ;
    v[18] = ( v[17] != 0ull ? v[17] : v[18] ) ;
    v[19] = ( v[17] != 0ull ? v[22] : v[19] ) ;
    v[20] = ( v[17] != 0ull ? v[23] : v[20] ) ;
    v[21] = ( v[17] != 0ull ? v[13] : v[21] ) ;
    v[23] = ( v[23] | v[22] ) ;
    v[22] = v[17] ;
    }
  v[24] = ( ( v[18] << 32ull ) | v[19] ) ;
  v[21] = ( v[21] * 32ull ) ;
  v[26] = ( ( v[21] < 165ull ? 1ull : 0ull ) != 0ull ? ( 165ull - v[21] ) : 0ull ) ;
  v[25] = ( ( ( v[25] + 32ull ) < 64ull ? ( v[24] >> ( v[25] + 32ull ) ) : 0ull ) != 0ull ? ( v[25] + 32ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 16ull ) < 64ull ? ( v[24] >> ( v[25] + 16ull ) ) : 0ull ) != 0ull ? ( v[25] + 16ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 8ull ) < 64ull ? ( v[24] >> ( v[25] + 8ull ) ) : 0ull ) != 0ull ? ( v[25] + 8ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 4ull ) < 64ull ? ( v[24] >> ( v[25] + 4ull ) ) : 0ull ) != 0ull ? ( v[25] + 4ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 2ull ) < 64ull ? ( v[24] >> ( v[25] + 2ull ) ) : 0ull ) != 0ull ? ( v[25] + 2ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 1ull ) < 64ull ? ( v[24] >> ( v[25] + 1ull ) ) : 0ull ) != 0ull ? ( v[25] + 1ull ) : v[25] ) ;
  v[27] = ( ( ( v[25] + 1ull ) < ( v[26] + 8ull ) ? 1ull : 0ull ) != 0ull ? v[26] : ( v[25] - 7ull ) ) ;
  v[28] = ( v[27] < 64ull ? ( v[24] >> v[27] ) : 0ull ) ;
  v[29] = ( ( ( ( v[27] - 1ull ) < 64ull ? ( v[24] >> ( v[27] - 1ull ) ) : 0ull ) & 1ull ) & ( ( v[28] & 1ull ) | ( 0ull < ( ( v[24] & ( ( ( v[27] - 1ull ) < 64ull ? ( 1ull << ( v[27] - 1ull ) ) : 0ull ) - 1ull ) ) | v[20] ) ? 1ull : 0ull ) ) ) ;
  v[30] = ( ( ( ( ( v[27] + v[21] ) - 165ull ) << 7ull ) + v[28] ) + v[29] ) ;
  v[30] = ( ( ( v[30] < 32640ull ? 1ull : 0ull ) != 0ull ? v[30] : 32640ull ) | ( ( v[15] & 1ull ) << 15ull ) ) ;
  v[30] = ( ( v[10] | ( v[11] & v[12] ) ) != 0ull ? 32704ull : ( v[11] != 0ull ? 32640ull : ( v[12] != 0ull ? 65408ull : v[30] ) ) ) ;
  return ( uint16_t ) v[30] ;
  }

extern "C" __global__ void cells ( const uint16_t *restrict x , const uint16_t *restrict y , uint16_t *restrict z , W rows , W cols , W n , W first ) {
__shared__ double sc [ 256ull ] , sd [ 256ull ] ;
W t = (W)threadIdx.x ;
W i = ( first + (W)blockIdx.x ) ;
if ( i < ( rows * cols ) ) {
const uint16_t *restrict xr = x + ( ( i / cols ) * n ) ;
const uint16_t *restrict yr = y + ( ( i % cols ) * n ) ;
double c = 0.0 , d = 0.0 ;
for ( W k = t ;
k < n ;
k = ( k + 256 ) ) {
double p = ( UP(xr[k]) * UP(yr[k]) ) ;
c = ( c + ( UP(xr[k]) * UP(yr[k]) ) ) ;
d = ( d + ABS(p) ) ;
}
sc[t] = c ;
sd[t] = d ;
for ( W h = 128ull ;
h != 0 ;
h = ( h / 2 ) ) {
SYNC ;
if ( t < h ) {
sc[t] = ( sc[t] + sc[t+h] ) ;
sd[t] = ( sd[t] + sd[t+h] ) ;
}
}
if ( t == 0 ) {
W m = ( ( ( n + 255 ) / 256 ) + 12 ) ;
double g = ( ( FP(0x3ff028f5c28f5c29ull) * (double)m ) * FP(0x3ca0000000000000ull) ) ;
c = sc[t] ;
d = sd[t] ;
double lo = ( c - ( g * d ) ) ;
double hi = ( c + ( g * d ) ) ;
W w[1] = {0} ;
W v[ 22ull ] = {0} ;
v[0] = BITS(lo) ;
v[1] = BITS(hi) ;
v[2] = BITS(d) ;
{
v[6] = ( ( v[0] >> 52ull ) & 2047ull ) ;
v[7] = ( v[6] != 0ull ? v[6] : 1ull ) ;
v[8] = ( ( v[0] & 4503599627370495ull ) + ( v[6] != 0ull ? 4503599627370496ull : 0ull ) ) ;
v[9] = ( ( v[7] < 897ull ? 1ull : 0ull ) != 0ull ? ( ( ( 942ull - v[7] ) < 63ull ? 1ull : 0ull ) != 0ull ? ( 942ull - v[7] ) : 63ull ) : 45ull ) ;
v[10] = ( v[9] < 64ull ? ( v[8] >> v[9] ) : 0ull ) ;
v[11] = ( 2ull * ( v[8] & ( ( v[9] < 64ull ? ( 1ull << v[9] ) : 0ull ) - 1ull ) ) ) ;
v[12] = ( ( ( v[7] < 897ull ? 1ull : 0ull ) != 0ull ? 0ull : ( ( v[7] - 897ull ) * 128ull ) ) + ( v[10] + ( ( ( v[9] < 64ull ? ( 1ull << v[9] ) : 0ull ) < v[11] ? 1ull : 0ull ) | ( ( v[11] == ( v[9] < 64ull ? ( 1ull << v[9] ) : 0ull ) ? 1ull : 0ull ) & ( v[10] & 1ull ) ) ) ) ) ;
v[13] = ( ( 32640ull < v[12] ? 1ull : 0ull ) != 0ull ? 32640ull : v[12] ) ;
v[14] = ( ( v[1] >> 52ull ) & 2047ull ) ;
v[15] = ( v[14] != 0ull ? v[14] : 1ull ) ;
v[16] = ( ( v[1] & 4503599627370495ull ) + ( v[14] != 0ull ? 4503599627370496ull : 0ull ) ) ;
v[17] = ( ( v[15] < 897ull ? 1ull : 0ull ) != 0ull ? ( ( ( 942ull - v[15] ) < 63ull ? 1ull : 0ull ) != 0ull ? ( 942ull - v[15] ) : 63ull ) : 45ull ) ;
v[18] = ( v[17] < 64ull ? ( v[16] >> v[17] ) : 0ull ) ;
v[19] = ( 2ull * ( v[16] & ( ( v[17] < 64ull ? ( 1ull << v[17] ) : 0ull ) - 1ull ) ) ) ;
v[20] = ( ( ( v[15] < 897ull ? 1ull : 0ull ) != 0ull ? 0ull : ( ( v[15] - 897ull ) * 128ull ) ) + ( v[18] + ( ( ( v[17] < 64ull ? ( 1ull << v[17] ) : 0ull ) < v[19] ? 1ull : 0ull ) | ( ( v[19] == ( v[17] < 64ull ? ( 1ull << v[17] ) : 0ull ) ? 1ull : 0ull ) & ( v[18] & 1ull ) ) ) ) ) ;
v[21] = ( ( 32640ull < v[20] ? 1ull : 0ull ) != 0ull ? 32640ull : v[20] ) ;
v[4] = ( v[13] + ( ( v[0] >> 63ull ) << 15ull ) ) ;
v[5] = ( v[21] + ( ( v[1] >> 63ull ) << 15ull ) ) ;
v[3] = ( ( v[6] == 2047ull ? 1ull : 0ull ) != 0ull ? 0ull : ( ( v[14] == 2047ull ? 1ull : 0ull ) != 0ull ? 0ull : ( ( v[2] << 1ull ) != 0ull ? ( ( v[4] == v[5] ? 1ull : 0ull ) != 0ull ? ( v[13] != 0ull ? 1ull : 0ull ) : 0ull ) : 0ull ) ) ) ;
}
z[i] = v[3] != 0 ? (uint16_t)v[4] : answer ( xr , yr , n ) ;
}
}
}
extern "C" int start_all ( const uint16_t *x , const uint16_t *y , uint16_t *z , W rows , W cols , W n ) {
for ( W first = 0 ;
first < rows * cols ;
first += 8388607ull ) {
W left = rows * cols - first ;
W blocks = left / 1ull + ( left % 1ull != 0 ? 1 : 0 ) ;
START ( ( blocks < 8388607ull ? blocks : 8388607ull ) , 256ull , x , y , z , rows , cols , n , first ) ;
}
return FINISH ;
}

#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint32_t answer ( const uint32_t *restrict x , const uint32_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 14ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( ( v[1] << 32ull ) + v[0] ) ;
    v[3] = ( v[2] >> 63ull ) ;
    v[4] = ( v[3] != 0ull ? ( 0ull - v[2] ) : v[2] ) ;
    v[5] = v[4] ;
    v[7] = 0ull ;
    for ( W j = 0ull ; j < 64ull ; j ++ ) {
      v[6] = j ;
      v[8] = ( v[5] < 9223372036854775808ull ? 1ull : 0ull ) ;
      v[5] = ( v[8] != 0ull ? ( v[5] << 1ull ) : v[5] ) ;
      v[7] = ( v[8] != 0ull ? ( v[7] + 1ull ) : v[7] ) ;
      }
    v[9] = ( v[5] >> 40ull ) ;
    v[10] = ( v[5] & 1099511627775ull ) ;
    v[11] = ( ( 549755813888ull < v[10] ? 1ull : 0ull ) != 0ull ? 1ull : ( ( v[10] == 549755813888ull ? 1ull : 0ull ) != 0ull ? ( v[9] & 1ull ) : 0ull ) ) ;
    v[12] = ( v[4] != 0ull ? ( ( ( ( 189ull - v[7] ) << 23ull ) + v[9] ) + v[11] ) : 0ull ) ;
    v[13] = ( v[12] + ( v[3] << 31ull ) ) ;
    }
  return ( uint32_t ) v[13] ;
  }

extern "C" __global__ void cells ( const uint32_t *restrict x , const uint32_t *restrict y , uint32_t *restrict z , W rows , W cols , W n , W first ) {
W i = ( first + ( ( (W)blockIdx.x * (W)blockDim.x ) + (W)threadIdx.x ) ) ;
if ( i < ( rows * cols ) ) {
z [ i ] = answer ( x + ( i * n ) , y + ( i * n ) , n ) ;
}
}
extern "C" int start_all ( const uint32_t *x , const uint32_t *y , uint32_t *z , W rows , W cols , W n ) {
for ( W first = 0 ;
first < rows * cols ;
first += 2147483520ull ) {
W left = rows * cols - first ;
W blocks = left / 128ull + ( left % 128ull != 0 ? 1 : 0 ) ;
START ( ( blocks < 16777215ull ? blocks : 16777215ull ) , 128ull , x , y , z , rows , cols , n , first ) ;
}
return FINISH ;
}

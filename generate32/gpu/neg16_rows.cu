#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint16_t answer ( const uint16_t *restrict x , const uint16_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 3ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( ( 32640ull < ( v[0] & 32767ull ) ? 1ull : 0ull ) != 0ull ? 32704ull : ( ( v[0] >> 15ull ) != 0ull ? ( v[0] - 32768ull ) : ( v[0] + 32768ull ) ) ) ;
    }
  return ( uint16_t ) v[2] ;
  }

extern "C" __global__ void cells ( const uint16_t *restrict x , const uint16_t *restrict y , uint16_t *restrict z , W rows , W cols , W n , W first ) {
W i = ( first + ( ( (W)blockIdx.x * (W)blockDim.x ) + (W)threadIdx.x ) ) ;
if ( i < ( rows * cols ) ) {
z [ i ] = answer ( x + ( i * n ) , y + ( i * n ) , n ) ;
}
}
extern "C" int start_all ( const uint16_t *x , const uint16_t *y , uint16_t *z , W rows , W cols , W n ) {
for ( W first = 0 ;
first < rows * cols ;
first += 2147483520ull ) {
W left = rows * cols - first ;
W blocks = left / 128ull + ( left % 128ull != 0 ? 1 : 0 ) ;
START ( ( blocks < 16777215ull ? blocks : 16777215ull ) , 128ull , x , y , z , rows , cols , n , first ) ;
}
return FINISH ;
}

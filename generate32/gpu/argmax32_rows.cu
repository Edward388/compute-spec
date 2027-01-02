#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint32_t answer ( const uint32_t *restrict x , const uint32_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 8ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( v[0] & 2147483647ull ) ;
    v[3] = ( ( 2139095040ull < v[2] ? 1ull : 0ull ) != 0ull ? 4294967297ull : ( ( v[0] >> 31ull ) != 0ull ? ( 2147483649ull - v[2] ) : ( v[2] + 2147483649ull ) ) ) ;
    v[6] = ( v[4] < v[3] ? 1ull : 0ull ) ;
    v[5] = ( v[6] != 0ull ? v[7] : v[5] ) ;
    v[4] = ( v[6] != 0ull ? v[3] : v[4] ) ;
    v[7] = ( v[7] + 1ull ) ;
    }
  return ( uint32_t ) v[5] ;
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

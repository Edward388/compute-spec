#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint16_t answer ( const uint32_t *restrict x , const uint32_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 61ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[40] = ( v[43] != 0ull ? v[40] : v[0] ) ;
    v[41] = ( v[43] != 0ull ? v[41] : v[1] ) ;
    v[42] = ( v[43] != 0ull ? v[0] : v[42] ) ;
    v[39] = ( v[43] != 0ull ? v[1] : v[39] ) ;
    v[43] = 1ull ;
    }
  v[44] = ( ( v[41] << 32ull ) | v[42] ) ;
  v[45] = ( ( v[44] & 4503599627370495ull ) | 4503599627370496ull ) ;
  v[46] = ( ( v[44] >> 52ull ) - 1ull ) ;
  v[47] = ( v[40] >> 23ull ) ;
  v[48] = ( v[47] != 0ull ? ( ( v[40] & 8388607ull ) | 8388608ull ) : ( v[40] & 8388607ull ) ) ;
  v[49] = ( v[47] != 0ull ? ( v[47] - 1ull ) : 0ull ) ;
  v[24] = v[48] ;
  v[25] = 0ull ;
  v[25] = ( ( ( v[25] + 16ull ) < 64ull ? ( v[24] >> ( v[25] + 16ull ) ) : 0ull ) != 0ull ? ( v[25] + 16ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 8ull ) < 64ull ? ( v[24] >> ( v[25] + 8ull ) ) : 0ull ) != 0ull ? ( v[25] + 8ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 4ull ) < 64ull ? ( v[24] >> ( v[25] + 4ull ) ) : 0ull ) != 0ull ? ( v[25] + 4ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 2ull ) < 64ull ? ( v[24] >> ( v[25] + 2ull ) ) : 0ull ) != 0ull ? ( v[25] + 2ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 1ull ) < 64ull ? ( v[24] >> ( v[25] + 1ull ) ) : 0ull ) != 0ull ? ( v[25] + 1ull ) : v[25] ) ;
  v[50] = ( ( 52ull - v[25] ) < 64ull ? ( v[48] << ( 52ull - v[25] ) ) : 0ull ) ;
  v[51] = ( v[45] != 0ull ? ( v[50] / v[45] ) : 0ull ) ;
  v[52] = ( v[45] != 0ull ? ( v[50] % v[45] ) : v[50] ) ;
  v[51] = ( ( v[51] << 10ull ) + ( v[45] != 0ull ? ( ( v[52] << 10ull ) / v[45] ) : 0ull ) ) ;
  v[52] = ( v[45] != 0ull ? ( ( v[52] << 10ull ) % v[45] ) : ( v[52] << 10ull ) ) ;
  v[51] = ( ( v[51] << 10ull ) + ( v[45] != 0ull ? ( ( v[52] << 10ull ) / v[45] ) : 0ull ) ) ;
  v[52] = ( v[45] != 0ull ? ( ( v[52] << 10ull ) % v[45] ) : ( v[52] << 10ull ) ) ;
  v[51] = ( ( v[51] << 10ull ) + ( v[45] != 0ull ? ( ( v[52] << 10ull ) / v[45] ) : 0ull ) ) ;
  v[52] = ( v[45] != 0ull ? ( ( v[52] << 10ull ) % v[45] ) : ( v[52] << 10ull ) ) ;
  v[51] = ( ( v[51] << 10ull ) + ( v[45] != 0ull ? ( ( v[52] << 10ull ) / v[45] ) : 0ull ) ) ;
  v[52] = ( v[45] != 0ull ? ( ( v[52] << 10ull ) % v[45] ) : ( v[52] << 10ull ) ) ;
  v[51] = ( ( v[51] << 10ull ) + ( v[45] != 0ull ? ( ( v[52] << 10ull ) / v[45] ) : 0ull ) ) ;
  v[52] = ( v[45] != 0ull ? ( ( v[52] << 10ull ) % v[45] ) : ( v[52] << 10ull ) ) ;
  v[51] = ( ( v[51] << 10ull ) + ( v[45] != 0ull ? ( ( v[52] << 10ull ) / v[45] ) : 0ull ) ) ;
  v[52] = ( v[45] != 0ull ? ( ( v[52] << 10ull ) % v[45] ) : ( v[52] << 10ull ) ) ;
  v[53] = ( v[51] >> 60ull ) ;
  v[55] = ( ( ( ( ( ( ( v[53] + v[49] ) + v[25] ) + 1894ull ) - v[46] ) << 52ull ) + ( ( 7ull + v[53] ) < 64ull ? ( v[51] >> ( 7ull + v[53] ) ) : 0ull ) ) + ( ( ( ( ( 7ull + v[53] ) - 1ull ) < 64ull ? ( v[51] >> ( ( 7ull + v[53] ) - 1ull ) ) : 0ull ) & 1ull ) & ( ( ( ( ( 7ull + v[53] ) < 64ull ? ( v[51] >> ( 7ull + v[53] ) ) : 0ull ) & 1ull ) | ( 0ull < ( v[51] & ( ( ( ( 7ull + v[53] ) - 1ull ) < 64ull ? ( 1ull << ( ( 7ull + v[53] ) - 1ull ) ) : 0ull ) - 1ull ) ) ? 1ull : 0ull ) ) | ( 0ull < v[52] ? 1ull : 0ull ) ) ) ) ;
  v[56] = ( ( v[55] & 4503599627370495ull ) | 4503599627370496ull ) ;
  v[57] = ( ( v[55] >> 52ull ) - 1ull ) ;
  v[58] = ( ( v[57] < 896ull ? 1ull : 0ull ) != 0ull ? ( 941ull - v[57] ) : 45ull ) ;
  v[59] = ( ( ( ( ( v[58] + v[57] ) - 941ull ) << 7ull ) + ( v[58] < 64ull ? ( v[56] >> v[58] ) : 0ull ) ) + ( ( ( ( v[58] - 1ull ) < 64ull ? ( v[56] >> ( v[58] - 1ull ) ) : 0ull ) & 1ull ) & ( ( ( ( v[58] < 64ull ? ( v[56] >> v[58] ) : 0ull ) & 1ull ) | ( 0ull < ( v[56] & ( ( ( v[58] - 1ull ) < 64ull ? ( 1ull << ( v[58] - 1ull ) ) : 0ull ) - 1ull ) ) ? 1ull : 0ull ) ) | ( 0ull < 0ull ? 1ull : 0ull ) ) ) ) ;
  v[59] = ( ( v[59] < 32640ull ? 1ull : 0ull ) != 0ull ? v[59] : 32640ull ) ;
  v[60] = ( ( ( ( v[39] >> 23ull ) & 255ull ) == 255ull ? 1ull : 0ull ) != 0ull ? ( ( ( 0ull < ( v[39] & 8388607ull ) ? 1ull : 0ull ) | ( ( v[39] >> 31ull ) == 0ull ? 1ull : 0ull ) ) != 0ull ? 32704ull : 0ull ) : ( ( ( 1065353216ull < v[40] ? 1ull : 0ull ) | ( ( ( v[44] >> 52ull ) < 1023ull ? 1ull : 0ull ) | ( 1063ull < ( v[44] >> 52ull ) ? 1ull : 0ull ) ) ) != 0ull ? 65535ull : ( v[48] != 0ull ? v[59] : 0ull ) ) ) ;
  return ( uint16_t ) v[60] ;
  }

extern "C" __global__ void cells ( const uint32_t *restrict x , const uint32_t *restrict y , uint16_t *restrict z , W rows , W cols , W n , W first ) {
W i = ( first + ( ( (W)blockIdx.x * (W)blockDim.x ) + (W)threadIdx.x ) ) ;
if ( i < ( rows * cols ) ) {
z [ i ] = answer ( x + ( i * n ) , y + ( i * n ) , n ) ;
}
}
extern "C" int start_all ( const uint32_t *x , const uint32_t *y , uint16_t *z , W rows , W cols , W n ) {
for ( W first = 0 ;
first < rows * cols ;
first += 2147483520ull ) {
W left = rows * cols - first ;
W blocks = left / 128ull + ( left % 128ull != 0 ? 1 : 0 ) ;
START ( ( blocks < 16777215ull ? blocks : 16777215ull ) , 128ull , x , y , z , rows , cols , n , first ) ;
}
return FINISH ;
}

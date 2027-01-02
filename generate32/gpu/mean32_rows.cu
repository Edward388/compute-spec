#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint32_t answer ( const uint32_t *restrict x , const uint32_t *restrict y , W n ) {
  W w [ 19ull ] = {0} ;
  W v [ 51ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[1] = 1065353216ull ;
    v[2] = ( ( v[0] >> 23ull ) & 255ull ) ;
    v[3] = ( ( v[1] >> 23ull ) & 255ull ) ;
    v[4] = ( ( v[0] & 8388607ull ) + ( v[2] != 0ull ? 8388608ull : 0ull ) ) ;
    v[5] = ( ( v[1] & 8388607ull ) + ( v[3] != 0ull ? 8388608ull : 0ull ) ) ;
    v[6] = ( ( ( v[2] != 0ull ? v[2] : 1ull ) + ( v[3] != 0ull ? v[3] : 1ull ) ) - 2ull ) ;
    v[7] = ( ( v[0] ^ v[1] ) >> 31ull ) ;
    v[8] = ( ( v[2] == 255ull ? 1ull : 0ull ) | ( v[3] == 255ull ? 1ull : 0ull ) ) ;
    v[10] = ( v[10] | ( v[8] & ( ( ( ( ( v[2] == 255ull ? 1ull : 0ull ) & ( 8388608ull < v[4] ? 1ull : 0ull ) ) | ( ( v[3] == 255ull ? 1ull : 0ull ) & ( 8388608ull < v[5] ? 1ull : 0ull ) ) ) | ( v[4] == 0ull ? 1ull : 0ull ) ) | ( v[5] == 0ull ? 1ull : 0ull ) ) ) ) ;
    v[11] = ( v[11] | ( v[8] & ( v[7] ^ 1ull ) ) ) ;
    v[12] = ( v[12] | ( v[8] & v[7] ) ) ;
    v[31] = 1ull ;
    v[32] = ( ( ( v[32] | v[8] ) | ( v[7] ^ 1ull ) ) | ( ( 0ull < v[4] ? 1ull : 0ull ) & ( 0ull < v[5] ? 1ull : 0ull ) ) ) ;
    v[9] = ( v[8] != 0ull ? 0ull : ( v[4] * v[5] ) ) ;
    if ( ( ( v[6] >> 5ull ) + 0ull ) < 19ull ) {
      w [ ( ( v[6] >> 5ull ) + 0ull ) ] = ( v[7] != 0ull ? ( ( ( ( v[6] >> 5ull ) + 0ull ) < 19ull ? w [ ( ( v[6] >> 5ull ) + 0ull ) ] : 0ull ) - ( ( ( v[6] & 31ull ) < 64ull ? ( v[9] << ( v[6] & 31ull ) ) : 0ull ) & 4294967295ull ) ) : ( ( ( ( v[6] >> 5ull ) + 0ull ) < 19ull ? w [ ( ( v[6] >> 5ull ) + 0ull ) ] : 0ull ) + ( ( ( v[6] & 31ull ) < 64ull ? ( v[9] << ( v[6] & 31ull ) ) : 0ull ) & 4294967295ull ) ) ) ;
      }
    if ( ( ( v[6] >> 5ull ) + 1ull ) < 19ull ) {
      w [ ( ( v[6] >> 5ull ) + 1ull ) ] = ( v[7] != 0ull ? ( ( ( ( v[6] >> 5ull ) + 1ull ) < 19ull ? w [ ( ( v[6] >> 5ull ) + 1ull ) ] : 0ull ) - ( ( ( 32ull - ( v[6] & 31ull ) ) < 64ull ? ( v[9] >> ( 32ull - ( v[6] & 31ull ) ) ) : 0ull ) & 4294967295ull ) ) : ( ( ( ( v[6] >> 5ull ) + 1ull ) < 19ull ? w [ ( ( v[6] >> 5ull ) + 1ull ) ] : 0ull ) + ( ( ( 32ull - ( v[6] & 31ull ) ) < 64ull ? ( v[9] >> ( 32ull - ( v[6] & 31ull ) ) ) : 0ull ) & 4294967295ull ) ) ) ;
      }
    if ( ( ( v[6] >> 5ull ) + 2ull ) < 19ull ) {
      w [ ( ( v[6] >> 5ull ) + 2ull ) ] = ( v[7] != 0ull ? ( ( ( ( v[6] >> 5ull ) + 2ull ) < 19ull ? w [ ( ( v[6] >> 5ull ) + 2ull ) ] : 0ull ) - ( ( ( 64ull - ( v[6] & 31ull ) ) < 64ull ? ( v[9] >> ( 64ull - ( v[6] & 31ull ) ) ) : 0ull ) & 4294967295ull ) ) : ( ( ( ( v[6] >> 5ull ) + 2ull ) < 19ull ? w [ ( ( v[6] >> 5ull ) + 2ull ) ] : 0ull ) + ( ( ( 64ull - ( v[6] & 31ull ) ) < 64ull ? ( v[9] >> ( 64ull - ( v[6] & 31ull ) ) ) : 0ull ) & 4294967295ull ) ) ) ;
      }
    v[36] = ( v[36] + 1ull ) ;
    }
  v[14] = 0ull ;
  v[15] = 0ull ;
  for ( W j = 0ull ; j < 19ull ; j ++ ) {
    v[13] = j ;
    v[16] = ( ( ( ( v[13] < 19ull ? w [ v[13] ] : 0ull ) ^ v[15] ) - v[15] ) + v[14] ) ;
    v[17] = ( v[16] & 4294967295ull ) ;
    v[14] = ( ( ( v[16] + 9223372036854775808ull ) >> 32ull ) - 2147483648ull ) ;
    }
  v[15] = v[14] ;
  v[14] = 0ull ;
  for ( W j = 0ull ; j < 19ull ; j ++ ) {
    v[13] = j ;
    v[16] = ( ( ( ( v[13] < 19ull ? w [ v[13] ] : 0ull ) ^ v[15] ) - v[15] ) + v[14] ) ;
    v[17] = ( v[16] & 4294967295ull ) ;
    v[14] = ( ( ( v[16] + 9223372036854775808ull ) >> 32ull ) - 2147483648ull ) ;
    v[18] = ( v[17] != 0ull ? v[17] : v[18] ) ;
    v[19] = ( v[17] != 0ull ? v[22] : v[19] ) ;
    v[33] = ( v[17] != 0ull ? v[34] : v[33] ) ;
    v[20] = ( v[17] != 0ull ? v[23] : v[20] ) ;
    v[21] = ( v[17] != 0ull ? v[13] : v[21] ) ;
    v[23] = ( v[23] | v[34] ) ;
    v[34] = v[22] ;
    v[22] = v[17] ;
    }
  v[24] = v[18] ;
  v[25] = 0ull ;
  v[25] = ( ( ( v[25] + 16ull ) < 64ull ? ( v[24] >> ( v[25] + 16ull ) ) : 0ull ) != 0ull ? ( v[25] + 16ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 8ull ) < 64ull ? ( v[24] >> ( v[25] + 8ull ) ) : 0ull ) != 0ull ? ( v[25] + 8ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 4ull ) < 64ull ? ( v[24] >> ( v[25] + 4ull ) ) : 0ull ) != 0ull ? ( v[25] + 4ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 2ull ) < 64ull ? ( v[24] >> ( v[25] + 2ull ) ) : 0ull ) != 0ull ? ( v[25] + 2ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 1ull ) < 64ull ? ( v[24] >> ( v[25] + 1ull ) ) : 0ull ) != 0ull ? ( v[25] + 1ull ) : v[25] ) ;
  v[35] = ( ( ( ( 63ull - v[25] ) < 64ull ? ( v[18] << ( 63ull - v[25] ) ) : 0ull ) | ( ( 31ull - v[25] ) < 64ull ? ( v[19] << ( 31ull - v[25] ) ) : 0ull ) ) | ( ( v[25] + 1ull ) < 64ull ? ( v[33] >> ( v[25] + 1ull ) ) : 0ull ) ) ;
  v[20] = ( v[20] | ( v[33] & ( ( ( v[25] + 1ull ) < 64ull ? ( 1ull << ( v[25] + 1ull ) ) : 0ull ) - 1ull ) ) ) ;
  v[37] = ( ( ( ( ( v[25] + ( v[21] * 32ull ) ) + 724ull ) << 52ull ) + ( v[35] >> 11ull ) ) + ( ( ( ( 11ull - 1ull ) < 64ull ? ( v[35] >> ( 11ull - 1ull ) ) : 0ull ) & 1ull ) & ( ( ( ( v[35] >> 11ull ) & 1ull ) | ( 0ull < ( v[35] & ( ( ( 11ull - 1ull ) < 64ull ? ( 1ull << ( 11ull - 1ull ) ) : 0ull ) - 1ull ) ) ? 1ull : 0ull ) ) | ( 0ull < v[20] ? 1ull : 0ull ) ) ) ) ;
  v[38] = ( ( v[37] & 4503599627370495ull ) | 4503599627370496ull ) ;
  v[39] = ( ( v[37] >> 52ull ) - 1ull ) ;
  v[40] = ( v[36] != 0ull ? ( ( v[38] << 10ull ) / v[36] ) : 0ull ) ;
  v[41] = ( v[36] != 0ull ? ( ( v[38] << 10ull ) % v[36] ) : ( v[38] << 10ull ) ) ;
  v[42] = ( v[36] != 0ull ? ( ( v[41] << 32ull ) / v[36] ) : 0ull ) ;
  v[43] = ( v[36] != 0ull ? ( ( v[41] << 32ull ) % v[36] ) : ( v[41] << 32ull ) ) ;
  v[24] = v[40] ;
  v[25] = 0ull ;
  v[25] = ( ( ( v[25] + 32ull ) < 64ull ? ( v[24] >> ( v[25] + 32ull ) ) : 0ull ) != 0ull ? ( v[25] + 32ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 16ull ) < 64ull ? ( v[24] >> ( v[25] + 16ull ) ) : 0ull ) != 0ull ? ( v[25] + 16ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 8ull ) < 64ull ? ( v[24] >> ( v[25] + 8ull ) ) : 0ull ) != 0ull ? ( v[25] + 8ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 4ull ) < 64ull ? ( v[24] >> ( v[25] + 4ull ) ) : 0ull ) != 0ull ? ( v[25] + 4ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 2ull ) < 64ull ? ( v[24] >> ( v[25] + 2ull ) ) : 0ull ) != 0ull ? ( v[25] + 2ull ) : v[25] ) ;
  v[25] = ( ( ( v[25] + 1ull ) < 64ull ? ( v[24] >> ( v[25] + 1ull ) ) : 0ull ) != 0ull ? ( v[25] + 1ull ) : v[25] ) ;
  v[44] = ( ( ( 63ull - v[25] ) < 64ull ? ( v[40] << ( 63ull - v[25] ) ) : 0ull ) | ( ( v[25] - 31ull ) < 64ull ? ( v[42] >> ( v[25] - 31ull ) ) : 0ull ) ) ;
  v[45] = ( ( v[42] & ( ( ( v[25] - 31ull ) < 64ull ? ( 1ull << ( v[25] - 31ull ) ) : 0ull ) - 1ull ) ) | v[43] ) ;
  v[46] = ( ( ( ( ( ( v[25] - 31ull ) + v[39] ) - 31ull ) << 52ull ) + ( v[44] >> 11ull ) ) + ( ( ( ( 11ull - 1ull ) < 64ull ? ( v[44] >> ( 11ull - 1ull ) ) : 0ull ) & 1ull ) & ( ( ( ( v[44] >> 11ull ) & 1ull ) | ( 0ull < ( v[44] & ( ( ( 11ull - 1ull ) < 64ull ? ( 1ull << ( 11ull - 1ull ) ) : 0ull ) - 1ull ) ) ? 1ull : 0ull ) ) | ( 0ull < v[45] ? 1ull : 0ull ) ) ) ) ;
  v[47] = ( ( v[46] & 4503599627370495ull ) | 4503599627370496ull ) ;
  v[48] = ( ( v[46] >> 52ull ) - 1ull ) ;
  v[49] = ( ( v[48] < 896ull ? 1ull : 0ull ) != 0ull ? ( 925ull - v[48] ) : 29ull ) ;
  v[50] = ( ( ( ( ( v[49] + v[48] ) - 925ull ) << 23ull ) + ( v[49] < 64ull ? ( v[47] >> v[49] ) : 0ull ) ) + ( ( ( ( v[49] - 1ull ) < 64ull ? ( v[47] >> ( v[49] - 1ull ) ) : 0ull ) & 1ull ) & ( ( ( ( v[49] < 64ull ? ( v[47] >> v[49] ) : 0ull ) & 1ull ) | ( 0ull < ( v[47] & ( ( ( v[49] - 1ull ) < 64ull ? ( 1ull << ( v[49] - 1ull ) ) : 0ull ) - 1ull ) ) ? 1ull : 0ull ) ) | ( 0ull < 0ull ? 1ull : 0ull ) ) ) ) ;
  v[50] = ( ( v[50] < 2139095040ull ? 1ull : 0ull ) != 0ull ? v[50] : 2139095040ull ) ;
  v[30] = ( ( v[36] == 0ull ? 1ull : 0ull ) != 0ull ? 2143289344ull : ( ( v[10] | ( v[11] & v[12] ) ) != 0ull ? 2143289344ull : ( v[11] != 0ull ? 2139095040ull : ( v[12] != 0ull ? 4286578688ull : ( v[18] != 0ull ? ( v[50] | ( v[15] & 2147483648ull ) ) : 0ull ) ) ) ) ) ;
  return ( uint32_t ) v[30] ;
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

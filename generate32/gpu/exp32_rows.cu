#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint32_t answer ( const uint32_t *restrict x , const uint32_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 49ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( ( v[0] >> 23ull ) & 255ull ) ;
    v[3] = ( v[0] & 8388607ull ) ;
    v[4] = ( v[0] >> 31ull ) ;
    v[5] = ( v[2] != 0ull ? ( v[3] + 8388608ull ) : v[3] ) ;
    v[6] = ( v[2] != 0ull ? v[2] : 1ull ) ;
    v[7] = ( ( v[6] < 125ull ? 1ull : 0ull ) != 0ull ? 0ull : ( v[6] - 125ull ) ) ;
    v[8] = ( ( 150ull + v[7] ) - v[6] ) ;
    v[9] = 4611686018427387904ull ;
    v[10] = 4611686018427387904ull ;
    for ( W j = 0ull ; j < 17ull ; j ++ ) {
      v[11] = j ;
      v[12] = ( 17ull - v[11] ) ;
      v[13] = ( v[12] != 0ull ? ( ( ( v[8] - 25ull ) < 64ull ? ( ( ( ( v[5] * ( v[9] >> 31ull ) ) << 6ull ) + ( ( v[5] * ( v[9] & 2147483647ull ) ) >> 25ull ) ) >> ( v[8] - 25ull ) ) : 0ull ) / v[12] ) : 0ull ) ;
      v[14] = ( v[12] != 0ull ? ( ( ( v[8] - 25ull ) < 64ull ? ( ( ( ( v[5] * ( v[10] >> 31ull ) ) << 6ull ) + ( ( v[5] * ( v[10] & 2147483647ull ) ) >> 25ull ) ) >> ( v[8] - 25ull ) ) : 0ull ) / v[12] ) : 0ull ) ;
      v[15] = ( v[4] != 0ull ? ( ( 4611686018427387904ull < ( v[14] + 1ull ) ? 1ull : 0ull ) != 0ull ? 0ull : ( 4611686018427387904ull - ( v[14] + 1ull ) ) ) : ( 4611686018427387904ull + v[13] ) ) ;
      v[10] = ( v[4] != 0ull ? ( ( 4611686018427387904ull < v[13] ? 1ull : 0ull ) != 0ull ? 0ull : ( 4611686018427387904ull - v[13] ) ) : ( ( 4611686018427387904ull + v[14] ) + 1ull ) ) ;
      v[9] = v[15] ;
      }
    v[16] = ( ( v[9] < 1ull ? 1ull : 0ull ) != 0ull ? 0ull : ( v[9] - 1ull ) ) ;
    v[17] = 131010ull ;
    v[18] = ( v[10] + 1ull ) ;
    v[19] = 131010ull ;
    v[23] = 1ull ;
    v[44] = ( v[23] & ( 4611686018427387903ull < v[16] ? 1ull : 0ull ) ) ;
    v[17] = ( v[44] != 0ull ? ( v[17] + 1ull ) : v[17] ) ;
    v[16] = ( v[44] != 0ull ? ( v[16] >> 1ull ) : v[16] ) ;
    v[44] = ( v[23] & ( 4611686018427387903ull < v[16] ? 1ull : 0ull ) ) ;
    v[17] = ( v[44] != 0ull ? ( v[17] + 1ull ) : v[17] ) ;
    v[16] = ( v[44] != 0ull ? ( v[16] >> 1ull ) : v[16] ) ;
    for ( W j = 0ull ; j < 62ull ; j ++ ) {
      v[21] = j ;
      v[44] = ( v[23] & ( ( v[16] < 1152921504606846976ull ? 1ull : 0ull ) & ( 0ull < v[17] ? 1ull : 0ull ) ) ) ;
      v[16] = ( v[44] != 0ull ? ( v[16] << 1ull ) : v[16] ) ;
      v[17] = ( v[44] != 0ull ? ( v[17] - 1ull ) : v[17] ) ;
      }
    v[44] = ( v[23] & ( 4611686018427387903ull < v[18] ? 1ull : 0ull ) ) ;
    v[19] = ( v[44] != 0ull ? ( v[19] + 1ull ) : v[19] ) ;
    v[18] = ( v[44] != 0ull ? ( ( v[18] + 1ull ) >> 1ull ) : v[18] ) ;
    v[44] = ( v[23] & ( 4611686018427387903ull < v[18] ? 1ull : 0ull ) ) ;
    v[19] = ( v[44] != 0ull ? ( v[19] + 1ull ) : v[19] ) ;
    v[18] = ( v[44] != 0ull ? ( ( v[18] + 1ull ) >> 1ull ) : v[18] ) ;
    for ( W j = 0ull ; j < 62ull ; j ++ ) {
      v[21] = j ;
      v[44] = ( v[23] & ( ( v[18] < 1152921504606846976ull ? 1ull : 0ull ) & ( 0ull < v[19] ? 1ull : 0ull ) ) ) ;
      v[18] = ( v[44] != 0ull ? ( v[18] << 1ull ) : v[18] ) ;
      v[19] = ( v[44] != 0ull ? ( v[19] - 1ull ) : v[19] ) ;
      }
    v[22] = 0ull ;
    for ( W j = 0ull ; j < 8ull ; j ++ ) {
      v[20] = j ;
      v[23] = ( v[20] < v[7] ? 1ull : 0ull ) ;
      v[22] = ( v[22] | ( v[23] & ( ( ( ( 2ull * v[17] ) + 61ull ) < 131072ull ? 1ull : 0ull ) | ( ( ( 2ull * v[19] ) + 61ull ) < 131072ull ? 1ull : 0ull ) ) ) ) ;
      v[24] = ( v[16] >> 31ull ) ;
      v[25] = ( v[16] & 2147483647ull ) ;
      v[16] = ( v[23] != 0ull ? ( ( 2ull * ( v[24] * v[24] ) ) + ( ( ( 2ull * ( v[24] * v[25] ) ) + ( ( v[25] * v[25] ) >> 31ull ) ) >> 30ull ) ) : v[16] ) ;
      v[17] = ( v[23] != 0ull ? ( ( ( ( 2ull * v[17] ) + 61ull ) < 131072ull ? 1ull : 0ull ) != 0ull ? 0ull : ( ( ( 2ull * v[17] ) + 61ull ) - 131072ull ) ) : v[17] ) ;
      v[44] = ( v[23] & ( 4611686018427387903ull < v[16] ? 1ull : 0ull ) ) ;
      v[17] = ( v[44] != 0ull ? ( v[17] + 1ull ) : v[17] ) ;
      v[16] = ( v[44] != 0ull ? ( v[16] >> 1ull ) : v[16] ) ;
      v[44] = ( v[23] & ( 4611686018427387903ull < v[16] ? 1ull : 0ull ) ) ;
      v[17] = ( v[44] != 0ull ? ( v[17] + 1ull ) : v[17] ) ;
      v[16] = ( v[44] != 0ull ? ( v[16] >> 1ull ) : v[16] ) ;
      for ( W j = 0ull ; j < 62ull ; j ++ ) {
        v[21] = j ;
        v[44] = ( v[23] & ( ( v[16] < 1152921504606846976ull ? 1ull : 0ull ) & ( 0ull < v[17] ? 1ull : 0ull ) ) ) ;
        v[16] = ( v[44] != 0ull ? ( v[16] << 1ull ) : v[16] ) ;
        v[17] = ( v[44] != 0ull ? ( v[17] - 1ull ) : v[17] ) ;
        }
      v[24] = ( v[18] >> 31ull ) ;
      v[25] = ( v[18] & 2147483647ull ) ;
      v[18] = ( v[23] != 0ull ? ( ( ( 2ull * ( v[24] * v[24] ) ) + ( ( ( 2ull * ( v[24] * v[25] ) ) + ( ( v[25] * v[25] ) >> 31ull ) ) >> 30ull ) ) + 1ull ) : v[18] ) ;
      v[19] = ( v[23] != 0ull ? ( ( ( ( 2ull * v[19] ) + 61ull ) < 131072ull ? 1ull : 0ull ) != 0ull ? 0ull : ( ( ( 2ull * v[19] ) + 61ull ) - 131072ull ) ) : v[19] ) ;
      v[44] = ( v[23] & ( 4611686018427387903ull < v[18] ? 1ull : 0ull ) ) ;
      v[19] = ( v[44] != 0ull ? ( v[19] + 1ull ) : v[19] ) ;
      v[18] = ( v[44] != 0ull ? ( ( v[18] + 1ull ) >> 1ull ) : v[18] ) ;
      v[44] = ( v[23] & ( 4611686018427387903ull < v[18] ? 1ull : 0ull ) ) ;
      v[19] = ( v[44] != 0ull ? ( v[19] + 1ull ) : v[19] ) ;
      v[18] = ( v[44] != 0ull ? ( ( v[18] + 1ull ) >> 1ull ) : v[18] ) ;
      for ( W j = 0ull ; j < 62ull ; j ++ ) {
        v[21] = j ;
        v[44] = ( v[23] & ( ( v[18] < 1152921504606846976ull ? 1ull : 0ull ) & ( 0ull < v[19] ? 1ull : 0ull ) ) ) ;
        v[18] = ( v[44] != 0ull ? ( v[18] << 1ull ) : v[18] ) ;
        v[19] = ( v[44] != 0ull ? ( v[19] - 1ull ) : v[19] ) ;
        }
      }
    v[43] = ( v[22] | ( ( ( v[17] + 298ull ) < 131072ull ? 1ull : 0ull ) | ( ( v[19] + 298ull ) < 131072ull ? 1ull : 0ull ) ) ) ;
    v[43] = ( v[43] | ( ( ( v[16] < 1152921504606846976ull ? 1ull : 0ull ) | ( 4611686018427387903ull < v[16] ? 1ull : 0ull ) ) | ( ( v[18] < 1152921504606846976ull ? 1ull : 0ull ) | ( 4611686018427387903ull < v[18] ? 1ull : 0ull ) ) ) ) ;
    v[26] = ( ( v[17] + 298ull ) - 131072ull ) ;
    v[46] = ( ( ( v[16] < 2305843009213693952ull ? 1ull : 0ull ) != 0ull ? 60ull : 61ull ) + v[26] ) ;
    v[29] = ( ( v[46] < 172ull ? 1ull : 0ull ) != 0ull ? 149ull : ( v[46] - 23ull ) ) ;
    v[30] = ( v[29] - v[26] ) ;
    v[31] = ( v[30] < 64ull ? ( v[16] >> v[30] ) : 0ull ) ;
    v[32] = ( v[16] & ( ( v[30] < 64ull ? ( 1ull << v[30] ) : 0ull ) - 1ull ) ) ;
    v[47] = ( ( v[30] - 1ull ) < 64ull ? ( 1ull << ( v[30] - 1ull ) ) : 0ull ) ;
    v[33] = ( ( v[30] < 65ull ? 1ull : 0ull ) != 0ull ? ( ( v[47] < v[32] ? 1ull : 0ull ) | ( ( v[32] == v[47] ? 1ull : 0ull ) & ( v[31] & 1ull ) ) ) : 0ull ) ;
    v[48] = ( ( ( ( v[29] - 149ull ) * 8388608ull ) + v[31] ) + v[33] ) ;
    v[34] = ( ( v[48] < 2139095041ull ? 1ull : 0ull ) != 0ull ? v[48] : 2139095040ull ) ;
    v[35] = ( ( v[19] + 298ull ) - 131072ull ) ;
    v[46] = ( ( ( v[18] < 2305843009213693952ull ? 1ull : 0ull ) != 0ull ? 60ull : 61ull ) + v[35] ) ;
    v[37] = ( ( v[46] < 172ull ? 1ull : 0ull ) != 0ull ? 149ull : ( v[46] - 23ull ) ) ;
    v[38] = ( v[37] - v[35] ) ;
    v[39] = ( v[38] < 64ull ? ( v[18] >> v[38] ) : 0ull ) ;
    v[40] = ( v[18] & ( ( v[38] < 64ull ? ( 1ull << v[38] ) : 0ull ) - 1ull ) ) ;
    v[47] = ( ( v[38] - 1ull ) < 64ull ? ( 1ull << ( v[38] - 1ull ) ) : 0ull ) ;
    v[41] = ( ( v[38] < 65ull ? 1ull : 0ull ) != 0ull ? ( ( v[47] < v[40] ? 1ull : 0ull ) | ( ( v[40] == v[47] ? 1ull : 0ull ) & ( v[39] & 1ull ) ) ) : 0ull ) ;
    v[48] = ( ( ( ( v[37] - 149ull ) * 8388608ull ) + v[39] ) + v[41] ) ;
    v[42] = ( ( v[48] < 2139095041ull ? 1ull : 0ull ) != 0ull ? v[48] : 2139095040ull ) ;
    }
  return ( uint32_t ) ( ( v[2] == 255ull ? 1ull : 0ull ) != 0ull ? ( v[3] != 0ull ? 2143289344ull : ( v[4] != 0ull ? 0ull : 2139095040ull ) ) : ( ( v[2] < 134ull ? 1ull : 0ull ) != 0ull ? ( v[43] != 0ull ? 2143289345ull : ( ( v[34] == v[42] ? 1ull : 0ull ) != 0ull ? v[34] : 2143289345ull ) ) : ( v[4] != 0ull ? 0ull : 2139095040ull ) ) ) ;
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

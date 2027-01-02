#include <cuda_runtime.h>
#include <stdint.h>
typedef unsigned long long W;
#define restrict __restrict__
#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1
#define FINISH (cudaDeviceSynchronize() != cudaSuccess)
static __device__
uint16_t answer ( const uint16_t *restrict x , const uint16_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 44ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[1] = 0ull ;
    v[2] = ( v[0] & 32767ull ) ;
    v[3] = ( v[0] >> 15ull ) ;
    v[4] = ( v[2] >> 7ull ) ;
    v[5] = ( v[2] & 127ull ) ;
    v[6] = ( v[5] + 128ull ) ;
    v[7] = ( ( v[4] < 125ull ? 1ull : 0ull ) != 0ull ? 0ull : ( v[4] - 125ull ) ) ;
    v[8] = ( ( 134ull + v[7] ) - v[4] ) ;
    v[9] = 18014398509481984ull ;
    v[10] = 18014398509481984ull ;
    for ( W j = 0ull ; j < 17ull ; j ++ ) {
      v[11] = j ;
      v[12] = ( 17ull - v[11] ) ;
      v[13] = ( 18014398509481984ull - ( ( v[12] != 0ull ? ( ( v[8] < 64ull ? ( ( v[6] * v[10] ) >> v[8] ) : 0ull ) / v[12] ) : 0ull ) + 1ull ) ) ;
      v[14] = ( 18014398509481984ull - ( v[12] != 0ull ? ( ( v[8] < 64ull ? ( ( v[6] * v[9] ) >> v[8] ) : 0ull ) / v[12] ) : 0ull ) ) ;
      v[9] = v[13] ;
      v[10] = v[14] ;
      }
    v[15] = ( ( 9007199254740992ull < v[9] ? 1ull : 0ull ) & ( ( v[10] + 1ull ) < 18014398505287680ull ? 1ull : 0ull ) ) ;
    v[16] = ( ( v[9] - 1ull ) >> 22ull ) ;
    v[17] = 32ull ;
    v[18] = ( ( ( v[10] + 1ull ) >> 22ull ) + 1ull ) ;
    v[19] = 32ull ;
    for ( W j = 0ull ; j < 8ull ; j ++ ) {
      v[20] = j ;
      v[21] = ( v[20] < v[7] ? 1ull : 0ull ) ;
      v[22] = ( v[16] * v[16] ) ;
      v[23] = ( ( v[22] < 9223372036854775808ull ? 1ull : 0ull ) != 0ull ? 31ull : 32ull ) ;
      v[16] = ( v[21] != 0ull ? ( v[23] < 64ull ? ( v[22] >> v[23] ) : 0ull ) : v[16] ) ;
      v[17] = ( v[21] != 0ull ? ( ( 2ull * v[17] ) - v[23] ) : v[17] ) ;
      v[24] = ( v[18] * v[18] ) ;
      v[25] = ( ( v[24] < 9223372036854775808ull ? 1ull : 0ull ) != 0ull ? 31ull : 32ull ) ;
      v[18] = ( v[21] != 0ull ? ( ( v[25] < 64ull ? ( v[24] >> v[25] ) : 0ull ) + 1ull ) : v[18] ) ;
      v[19] = ( v[21] != 0ull ? ( ( 2ull * v[19] ) - v[25] ) : v[19] ) ;
      }
    v[26] = ( 2147483648ull + ( ( v[17] - 31ull ) < 64ull ? ( v[16] >> ( v[17] - 31ull ) ) : 0ull ) ) ;
    v[27] = ( ( 2147483648ull + ( ( v[19] - 31ull ) < 64ull ? ( v[18] >> ( v[19] - 31ull ) ) : 0ull ) ) + 1ull ) ;
    v[28] = ( v[3] != 0ull ? ( ( v[6] * v[16] ) << 23ull ) : ( v[6] << 55ull ) ) ;
    v[29] = ( v[3] != 0ull ? ( ( v[6] * v[18] ) << 23ull ) : ( v[6] << 55ull ) ) ;
    v[30] = ( v[27] != 0ull ? ( v[28] / v[27] ) : 0ull ) ;
    v[31] = ( ( v[26] != 0ull ? ( v[29] / v[26] ) : 0ull ) + 1ull ) ;
    v[32] = ( v[3] != 0ull ? ( ( v[4] + 898ull ) - v[17] ) : ( v[4] + 866ull ) ) ;
    v[33] = ( v[3] != 0ull ? ( ( v[4] + 898ull ) - v[19] ) : ( v[4] + 866ull ) ) ;
    v[34] = ( v[30] < 2147483648ull ? 1ull : 0ull ) ;
    v[30] = ( v[34] != 0ull ? ( v[30] << 1ull ) : v[30] ) ;
    v[32] = ( v[34] != 0ull ? ( v[32] - 1ull ) : v[32] ) ;
    v[34] = ( v[30] < 2147483648ull ? 1ull : 0ull ) ;
    v[30] = ( v[34] != 0ull ? ( v[30] << 1ull ) : v[30] ) ;
    v[32] = ( v[34] != 0ull ? ( v[32] - 1ull ) : v[32] ) ;
    v[34] = ( v[31] < 2147483648ull ? 1ull : 0ull ) ;
    v[31] = ( v[34] != 0ull ? ( v[31] << 1ull ) : v[31] ) ;
    v[33] = ( v[34] != 0ull ? ( v[33] - 1ull ) : v[33] ) ;
    v[34] = ( v[31] < 2147483648ull ? 1ull : 0ull ) ;
    v[31] = ( v[34] != 0ull ? ( v[31] << 1ull ) : v[31] ) ;
    v[33] = ( v[34] != 0ull ? ( v[33] - 1ull ) : v[33] ) ;
    v[35] = ( ( ( ( 2147483647ull < v[30] ? 1ull : 0ull ) & ( v[30] < 4294967296ull ? 1ull : 0ull ) ) & ( ( 2147483647ull < v[31] ? 1ull : 0ull ) & ( v[31] < 4294967296ull ? 1ull : 0ull ) ) ) & ( ( 725ull < v[32] ? 1ull : 0ull ) & ( 725ull < v[33] ? 1ull : 0ull ) ) ) ;
    v[36] = ( ( v[32] < 867ull ? 1ull : 0ull ) != 0ull ? ( 891ull - v[32] ) : 24ull ) ;
    v[42] = ( v[30] & ( ( v[36] < 64ull ? ( 1ull << v[36] ) : 0ull ) - 1ull ) ) ;
    v[43] = ( ( v[36] - 1ull ) < 64ull ? ( 1ull << ( v[36] - 1ull ) ) : 0ull ) ;
    v[37] = ( ( v[36] < 33ull ? 1ull : 0ull ) != 0ull ? ( ( v[43] < v[42] ? 1ull : 0ull ) | ( ( v[42] == v[43] ? 1ull : 0ull ) & ( ( v[36] < 64ull ? ( v[30] >> v[36] ) : 0ull ) & 1ull ) ) ) : 0ull ) ;
    v[38] = ( ( ( ( ( v[32] + v[36] ) - 891ull ) * 128ull ) + ( v[36] < 64ull ? ( v[30] >> v[36] ) : 0ull ) ) + v[37] ) ;
    v[38] = ( ( v[38] < 32641ull ? 1ull : 0ull ) != 0ull ? v[38] : 32640ull ) ;
    v[39] = ( ( v[33] < 867ull ? 1ull : 0ull ) != 0ull ? ( 891ull - v[33] ) : 24ull ) ;
    v[42] = ( v[31] & ( ( v[39] < 64ull ? ( 1ull << v[39] ) : 0ull ) - 1ull ) ) ;
    v[43] = ( ( v[39] - 1ull ) < 64ull ? ( 1ull << ( v[39] - 1ull ) ) : 0ull ) ;
    v[40] = ( ( v[39] < 33ull ? 1ull : 0ull ) != 0ull ? ( ( v[43] < v[42] ? 1ull : 0ull ) | ( ( v[42] == v[43] ? 1ull : 0ull ) & ( ( v[39] < 64ull ? ( v[31] >> v[39] ) : 0ull ) & 1ull ) ) ) : 0ull ) ;
    v[41] = ( ( ( ( ( v[33] + v[39] ) - 891ull ) * 128ull ) + ( v[39] < 64ull ? ( v[31] >> v[39] ) : 0ull ) ) + v[40] ) ;
    v[41] = ( ( v[41] < 32641ull ? 1ull : 0ull ) != 0ull ? v[41] : 32640ull ) ;
    }
  return ( uint16_t ) ( ( v[4] == 255ull ? 1ull : 0ull ) != 0ull ? ( v[5] != 0ull ? 32704ull : ( v[3] != 0ull ? 32768ull : 32640ull ) ) : ( ( v[4] < 117ull ? 1ull : 0ull ) != 0ull ? ( ( v[3] << 15ull ) + ( ( 1ull < v[4] ? 1ull : 0ull ) != 0ull ? ( v[2] - 128ull ) : ( ( ( ( v[4] != 0ull ? ( v[5] + 128ull ) : v[5] ) + 1ull ) - v[3] ) >> 1ull ) ) ) : ( ( 133ull < v[4] ? 1ull : 0ull ) != 0ull ? ( v[3] != 0ull ? 32768ull : v[0] ) : ( ( v[15] & ( v[35] & ( v[38] == v[41] ? 1ull : 0ull ) ) ) != 0ull ? ( ( v[3] << 15ull ) + v[38] ) : 32705ull ) ) ) ) ;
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

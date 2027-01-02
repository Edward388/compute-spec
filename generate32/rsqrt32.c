#include <stdint.h>
typedef uint64_t W;
uint32_t answer ( const uint32_t *restrict x , const uint32_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 24ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( ( v[0] >> 23ull ) & 255ull ) ;
    v[3] = ( v[0] & 8388607ull ) ;
    v[4] = ( v[0] >> 31ull ) ;
    v[5] = ( v[2] != 0ull ? ( v[3] + 8388608ull ) : v[3] ) ;
    v[6] = ( v[2] != 0ull ? ( v[2] - 1ull ) : 0ull ) ;
    v[7] = ( ( v[6] & 1ull ) < 64ull ? ( v[5] << ( v[6] & 1ull ) ) : 0ull ) ;
    v[8] = ( v[6] >> 1ull ) ;
    v[9] = 0ull ;
    for ( W j = 0ull ; j < 12ull ; j ++ ) {
      v[20] = j ;
      v[10] = ( v[7] < 8388608ull ? 1ull : 0ull ) ;
      v[7] = ( v[10] != 0ull ? ( v[7] << 2ull ) : v[7] ) ;
      v[9] = ( v[10] != 0ull ? ( v[9] + 1ull ) : v[9] ) ;
      }
    v[11] = ( v[7] != 0ull ? ( 549755813888ull / v[7] ) : 0ull ) ;
    v[12] = ( v[7] != 0ull ? ( 549755813888ull % v[7] ) : 549755813888ull ) ;
    v[13] = ( ( v[11] << 32ull ) + ( v[7] != 0ull ? ( ( v[12] << 32ull ) / v[7] ) : 0ull ) ) ;
    v[14] = ( v[7] != 0ull ? ( ( v[12] << 32ull ) % v[7] ) : ( v[12] << 32ull ) ) ;
    v[16] = 0ull ;
    for ( W j = 0ull ; j < 25ull ; j ++ ) {
      v[21] = j ;
      v[15] = ( v[16] + ( ( 24ull - v[21] ) < 64ull ? ( 1ull << ( 24ull - v[21] ) ) : 0ull ) ) ;
      v[16] = ( ( ( v[15] * v[15] ) < ( v[13] + 1ull ) ? 1ull : 0ull ) != 0ull ? v[15] : v[16] ) ;
      }
    v[17] = ( ( v[16] * v[16] ) + v[16] ) ;
    v[18] = ( ( v[17] < v[13] ? 1ull : 0ull ) != 0ull ? 1ull : ( ( ( ( 4ull * ( v[17] - v[13] ) ) + 1ull ) * v[7] ) < ( 4ull * v[14] ) ? 1ull : 0ull ) ) ;
    v[19] = ( v[16] + v[18] ) ;
    v[22] = ( ( 188ull + v[9] ) - v[8] ) ;
    v[23] = ( ( ( v[22] + 1ull ) << 23ull ) + ( v[19] - 8388608ull ) ) ;
    }
  return ( uint32_t ) ( ( v[2] == 255ull ? 1ull : 0ull ) != 0ull ? ( ( v[3] == 0ull ? 1ull : 0ull ) != 0ull ? ( v[4] != 0ull ? 2143289344ull : 0ull ) : 2143289344ull ) : ( ( v[5] == 0ull ? 1ull : 0ull ) != 0ull ? ( v[4] != 0ull ? 4286578688ull : 2139095040ull ) : ( v[4] != 0ull ? 2143289344ull : v[23] ) ) ) ;
  }


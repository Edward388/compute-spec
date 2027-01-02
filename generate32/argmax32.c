#include <stdint.h>
typedef uint64_t W;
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


#include <stdint.h>
typedef uint64_t W;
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


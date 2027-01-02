#include <stdint.h>
typedef uint64_t W;
uint32_t answer ( const uint16_t *restrict x , const uint16_t *restrict y , W n ) {
  W w [ 1ull ] = {0} ;
  W v [ 3ull ] = {0} ;
  for ( W k = 0ull ; k < n ; k ++ ) {
    v[0] = x [ k ] ;
    v[1] = y [ k ] ;
    v[2] = ( v[0] << 16ull ) ;
    }
  return ( uint32_t ) v[2] ;
  }


/* the exact routine written by hand, for the CPU */
#include <stdint.h>
#include "unit.h"
uint16_t ref_exact(const uint16_t *x, const uint16_t *y, int K) { return cell_exact(x, y, K); }

#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

typedef unsigned long size_t;
extern void* malloc(size_t size);

#define PY_INT 0
#define PY_DOUBLE 1
#define PY_STRING 2

/*@ Extern Coq
      (EncodedPyValues : list Z -> Prop)
      (FilterIntegersFlat : list Z -> list Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p022_filter_integers */

int* p022_filter_integers(const int* values, int values_size, int* return_size)
/*@ With (flat : list Z)
    Require
      0 <= values_size && values_size <= INT_MAX / 4 &&
      Zlength(flat) == 2 * values_size &&
      IntArray::full(values, 2 * values_size, flat) * has_int_permission(return_size) &&
      EncodedPyValues(flat)
    Ensure
      IntArray::full(values, 2 * values_size, flat) &&
      ((*return_size == 0 && __return == 0) ||
       (exists out_l,
          FilterIntegersFlat(flat, out_l) &&
          *return_size == Zlength(out_l) &&
          0 <= *return_size && *return_size <= values_size &&
          IntArray::full(__return, *return_size, out_l)))
*/
{
    int out_size = 0;
    int* out = (int*)malloc((size_t)values_size * sizeof(int));
    *return_size = 0;
    if (out == 0) {
        return 0;
    }
    for (int i = 0; i < values_size; ++i) {
        if (values[2 * i] == PY_INT) {
            out[out_size++] = values[2 * i + 1];
        }
    }
    *return_size = out_size;
    return out;
}

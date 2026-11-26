#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

typedef unsigned long size_t;
extern void* malloc(size_t size);

#define PY_INT 0
#define PY_DOUBLE 1
#define PY_STRING 2

typedef struct {
    int* data;
    int size;
} IntArray;

/*@ Extern Coq (FilterIntegersFlat : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p022_filter_integers */

IntArray p022_filter_integers(const int* values, int values_size)
/*@ With (flat : list Z)
    Require
      0 <= values_size && values_size <= INT_MAX / 2 &&
      Zlength(flat) == 2 * values_size &&
      IntArray::full(values, 2 * values_size, flat) &&
      (forall (k : Z),
        (0 <= k && k < values_size) =>
        (0 <= flat[2 * k] && flat[2 * k] <= 2)) &&
      (forall (k : Z),
        (0 <= k && k < values_size) =>
        (INT_MIN <= flat[2 * k + 1] && flat[2 * k + 1] <= INT_MAX))
    Ensure
      IntArray::full(values, 2 * values_size, flat) &&
      ((__return.data == 0 &&
        __return.size == 0) ||
       (exists out_l,
          FilterIntegersFlat(flat, out_l) &&
          __return.size == Zlength(out_l) &&
          0 <= __return.size && __return.size <= values_size &&
          IntArray::full(__return.data, __return.size, out_l)))
*/
{
    IntArray out;
    out.size = 0;
    out.data = (int*)malloc((size_t)values_size * sizeof(int));
    if (out.data == 0) {
        return out;
    }
    for (int i = 0; i < values_size; ++i) {
        if (values[2 * i] == PY_INT) {
            out.data[out.size++] = values[2 * i + 1];
        }
    }
    return out;
}

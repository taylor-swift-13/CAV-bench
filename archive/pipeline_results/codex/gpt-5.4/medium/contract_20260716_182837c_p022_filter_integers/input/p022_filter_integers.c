#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

typedef enum {
    PY_INT,
    PY_DOUBLE,
    PY_STRING
} PyType;

typedef struct {
    PyType type;
    int i;
} PyValue;

/*@ Extern Coq (FilteredIntegers : list Z -> Z -> list Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p022_filter_integers */

void p022_filter_integers(PyValue* values, int values_size, int** out_data, int* out_size)
/*@ With (raw : list Z)
    Require
      0 <= values_size &&
      values_size <= INT_MAX / 2 &&
      Zlength(raw) == 2 * values_size &&
      (forall (k : Z),
        (0 <= k && k < values_size) =>
        (0 <= Znth(2 * k, raw, 0) &&
         Znth(2 * k, raw, 0) <= 2)) &&
      IntArray::full((int*)values, 2 * values_size, raw) *
      has_ptr_permission(out_data) *
      has_int_permission(out_size)
    Ensure
      IntArray::full((int*)values, 2 * values_size, raw) &&
      ((*out_data == 0 && *out_size == 0) ||
       (0 <= *out_size &&
        exists out,
          FilteredIntegers(raw, values_size, out) &&
          *out_size == Zlength(out) &&
          IntArray::full(*out_data, *out_size, out)))
*/
{
    int size = 0;
    int* out = (int*)malloc(values_size * sizeof(int));
    *out_size = 0;
    *out_data = out;
    if (out == 0) return;
    for (int i = 0; i < values_size; i++) {
        if (values[i].type == PY_INT)
            out[size++] = values[i].i;
    }
    *out_size = size;
}

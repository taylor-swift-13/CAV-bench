#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (filter_integer_values : list Z -> list Z -> list Z) */

void *malloc(unsigned long size);

enum PyTypeTag {
    PY_INT = 0,
    PY_DOUBLE = 1,
    PY_STRING = 2
};

typedef struct {
    int *data;
    int size;
} IntArray;

IntArray p022_filter_integers(const int *types, const int *int_values, int values_size)
/*@ With tys ints
    Require 0 <= values_size && values_size <= INT_MAX / 4 &&
            Zlength(tys) == values_size &&
            Zlength(ints) == values_size &&
            (forall (k: Z), (0 <= k && k < values_size) => 0 <= tys[k] && tys[k] <= 2) &&
            IntArray::full(types, values_size, tys) *
            IntArray::full(int_values, values_size, ints)
    Ensure IntArray::full(types, values_size, tys) *
           IntArray::full(int_values, values_size, ints) &&
           ((__return.data == 0 && __return.size == 0) ||
            (0 <= __return.size &&
             __return.size == Zlength(filter_integer_values(tys, ints)) &&
             __return.size <= values_size &&
             IntArray::seg(__return.data, 0, __return.size, filter_integer_values(tys, ints)) *
             IntArray::undef_seg(__return.data, __return.size, values_size)))
*/
{
    IntArray out;
    int i;

    out.size = 0;
    out.data = (int *)malloc(values_size * sizeof(int));
    if (out.data == 0) {
        return out;
    }
    for (i = 0; i < values_size; ++i) {
        if (types[i] == PY_INT) {
            out.data[out.size] = int_values[i];
            out.size++;
        }
    }
    return out;
}

#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

typedef struct {
    int* data;
    int size;
} IntArray;

int* p062_derivative(const int* xs, int xs_size, int* return_size)
/*@ With (l: list Z)
    Require
      0 <= xs_size && xs_size < INT_MAX &&
      return_size != 0 &&
      Zlength(l) == xs_size &&
      IntArray::full(xs, xs_size, l) * has_int_permission(return_size) &&
      (forall (i: Z), (0 <= i && i < xs_size) => INT_MIN <= l[i] && l[i] <= INT_MAX) &&
      (forall (i: Z), (1 <= i && i < xs_size) => INT_MIN <= i * l[i] && i * l[i] <= INT_MAX)
    Ensure
      IntArray::full(xs, xs_size, l) &&
      ((xs_size <= 1 &&
        *return_size == 0 &&
        __return == 0) ||
       (1 < xs_size &&
        ((*return_size == 0 &&
          __return == 0) ||
         (*return_size == xs_size - 1 &&
          exists out_l,
            Zlength(out_l) == xs_size - 1 &&
            (forall (k: Z), (0 <= k && k < xs_size - 1) => out_l[k] == (k + 1) * l[k + 1]) &&
            IntArray::full(__return, xs_size - 1, out_l)))))
*/
{
    int out_size = xs_size > 0 ? xs_size - 1 : 0;
    *return_size = out_size;
    if (out_size == 0) {
        return 0;
    }
    int* out = (int*)malloc(out_size * sizeof(int));
    if (out == 0) {
        *return_size = 0;
        return 0;
    }
    for (int i = 1; i < xs_size; ++i) {
        out[i - 1] = i * xs[i];
    }
    return out;
}

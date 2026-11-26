#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

void p062_derivative(int *out, int out_size, int *xs, int xs_size)
/*@ With l
    Require
      0 <= xs_size && xs_size < INT_MAX &&
      Zlength(l) == xs_size &&
      ((xs_size == 0 && out_size == 0) ||
       (0 < xs_size && out_size == xs_size - 1)) &&
      IntArray::undef_full(out, out_size) *
      IntArray::full(xs, xs_size, l) &&
      (forall (i : Z),
        (1 <= i && i < xs_size) =>
        INT_MIN <= i * l[i] && i * l[i] <= INT_MAX)
    Ensure
      IntArray::full(xs, xs_size, l) *
      exists dl,
        Zlength(dl) == out_size &&
        (forall (k : Z),
          (0 <= k && k < out_size) =>
          dl[k] == (k + 1) * l[k + 1]) &&
        IntArray::full(out, out_size, dl)
*/
{
    for (int i = 1; i < xs_size; ++i) {
        out[i - 1] = i * xs[i];
    }
}

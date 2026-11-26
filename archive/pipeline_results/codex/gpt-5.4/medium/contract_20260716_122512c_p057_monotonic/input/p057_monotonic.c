#include "verification_stdlib.h"
#include "verification_list.h"
#include "float_array_def.h"

int p057_monotonic(float *l, int l_size)
/*@ With (xs : list fp32) (d : fp32)
    Require
      0 <= l_size &&
      Zlength(xs) == l_size &&
      FloatArray::full(l, l_size, xs)
    Ensure
      FloatArray::full(l, l_size, xs) &&
      (__return == 0 || __return == 1) &&
      ((__return != 0) =>
        ((forall (i : Z),
            (0 <= i && i + 1 < l_size) =>
            Znth(i, xs, d) <= Znth(i + 1, xs, d)) ||
         (forall (i : Z),
            (0 <= i && i + 1 < l_size) =>
            Znth(i, xs, d) >= Znth(i + 1, xs, d)))) &&
      ((__return == 0) =>
        !((forall (i : Z),
             (0 <= i && i + 1 < l_size) =>
             Znth(i, xs, d) <= Znth(i + 1, xs, d)) ||
          (forall (i : Z),
             (0 <= i && i + 1 < l_size) =>
             Znth(i, xs, d) >= Znth(i + 1, xs, d))))
*/
{
    int incr = 0;
    int decr = 0;
    for (int i = 1; i < l_size; i++) {
        if (l[i] > l[i - 1]) {
            incr = 1;
        }
        if (l[i] < l[i - 1]) {
            decr = 1;
        }
    }
    if (incr + decr == 2) {
        return 0;
    }
    return 1;
}

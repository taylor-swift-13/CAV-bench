#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p057_monotonic(int *l, int l_size)
/*@ With (xs : list Z)
    Require 0 <= l_size && l_size < INT_MAX &&
            Zlength(xs) == l_size &&
            IntArray::full(l, l_size, xs)
    Ensure
      ((__return == 1 &&
        ((forall (i: Z), (0 <= i && i + 1 < l_size) => xs[i] <= xs[i + 1]) ||
         (forall (i: Z), (0 <= i && i + 1 < l_size) => xs[i] >= xs[i + 1]))) ||
       (__return == 0 &&
        (exists i, 0 <= i && i + 1 < l_size && xs[i] < xs[i + 1]) &&
        (exists i, 0 <= i && i + 1 < l_size && xs[i] > xs[i + 1]))) &&
      IntArray::full(l, l_size, xs)
*/
{
    int incr = 0;
    int decr = 0;
    int i;

    for (i = 1; i < l_size; i++) {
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

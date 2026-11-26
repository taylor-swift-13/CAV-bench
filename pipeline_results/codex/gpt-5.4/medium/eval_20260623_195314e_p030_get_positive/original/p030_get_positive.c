#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int *malloc_int_array(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure exists l, IntArray::full(__return, n, l)
*/;

int *p030_get_positive(int *l, int l_size, int *returnSize)
/*@ With (xs : list Z)
    Require 0 <= l_size && l_size < INT_MAX &&
            Zlength(xs) == l_size &&
            IntArray::full(l, l_size, xs) *
            has_int_permission(returnSize)
    Ensure exists ys idxs,
             Zlength(ys) == *returnSize &&
             Zlength(idxs) == *returnSize &&
             (forall (k: Z),
               (0 <= k && k < *returnSize) =>
               0 <= Znth(k, idxs, 0) && Znth(k, idxs, 0) < l_size &&
               0 < Znth(Znth(k, idxs, 0), xs, 0) &&
               Znth(k, ys, 0) == Znth(Znth(k, idxs, 0), xs, 0)) &&
             (forall (k: Z),
               (0 <= k && k + 1 < *returnSize) =>
               Znth(k, idxs, 0) < Znth(k + 1, idxs, 0)) &&
             (forall (i: Z),
               (0 <= i && i < l_size && 0 < Znth(i, xs, 0)) =>
               (exists (k: Z),
                 0 <= k && k < *returnSize &&
                 Znth(k, idxs, 0) == i)) &&
             IntArray::full(l, l_size, xs) *
             IntArray::full(__return, *returnSize, ys)
*/
{
    int positive_count = 0;
    for (int i = 0; i < l_size; ++i) {
        if (l[i] > 0) {
            ++positive_count;
        }
    }

    *returnSize = positive_count;
    int *ret = malloc_int_array(positive_count);
    int j = 0;
    for (int i = 0; i < l_size; ++i) {
        if (l[i] > 0) {
            ret[j] = l[i];
            ++j;
        }
    }
    return ret;
}

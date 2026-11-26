#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int *malloc_int_array(int n)
  /*@ Require n > 0 && emp
      Ensure exists l, IntArray::full(__return, n, l)
   */
  ;

int *p030_get_positive(const int *l, int l_size, int *returnSize)
/*@ With in_l
    Require 0 <= l_size && l_size <= 536870911 &&
            Zlength(in_l) == l_size &&
            IntArray::full(l, l_size, in_l) *
            has_int_permission(returnSize)
    Ensure IntArray::full(l, l_size, in_l) &&
           0 <= *returnSize && *returnSize <= l_size &&
           (((*returnSize == 0) &&
             (__return == 0) &&
             (forall (j: Z), (0 <= j && j < l_size) => in_l[j] <= 0)) ||
            (exists out_l, exists idxs,
             0 < *returnSize &&
             Zlength(out_l) == *returnSize &&
             Zlength(idxs) == *returnSize &&
             (forall (k: Z), (0 <= k && k < *returnSize) =>
                 0 <= idxs[k] && idxs[k] < l_size &&
                 out_l[k] == in_l[idxs[k]] &&
                 0 < out_l[k]) &&
             (forall (k1: Z), (0 <= k1 && k1 < *returnSize) =>
                 (forall (k2: Z), (k1 < k2 && k2 < *returnSize) =>
                     idxs[k1] < idxs[k2])) &&
             (forall (j: Z), (0 <= j && j < l_size && 0 < in_l[j]) =>
                 exists k, 0 <= k && k < *returnSize && idxs[k] == j) &&
             IntArray::full(__return, *returnSize, out_l)))
*/
{
    int count = 0;
    for (int i = 0; i < l_size; ++i) {
        if (l[i] > 0) {
            ++count;
        }
    }

    *returnSize = count;
    if (count == 0) {
        return 0;
    }

    int *out = malloc_int_array(count);
    int j = 0;
    for (int i = 0; i < l_size; ++i) {
        if (l[i] > 0) {
            out[j] = l[i];
            ++j;
        }
    }
    return out;
}

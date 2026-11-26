#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import Coq.Sorting.Permutation */
/*@ Extern Coq (Permutation : list Z -> list Z -> Prop) */

float p047_median(int *l, int l_size)
/*@ With (xs : list Z)
    Require 1 <= l_size &&
            l_size < INT_MAX &&
            Zlength(xs) == l_size &&
            IntArray::full(l, l_size, xs)
    Ensure exists ys,
      Zlength(ys) == l_size &&
      Permutation(xs, ys) &&
      (forall (i: Z), forall (j: Z),
          (0 <= i && i <= j && j < l_size) => ys[i] <= ys[j]) &&
      IntArray::full(l, l_size, ys) &&
      (l_size % 2 == 1 =>
        __return == (float)l[l_size / 2]) &&
      (l_size % 2 == 0 =>
        __return ==
          (((float)l[(l_size / 2) - 1]) +
           ((float)l[l_size / 2])) / 2.0f)
*/
{
    for (int i = 1; i < l_size; ++i) {
        int key = l[i];
        int j = i - 1;
        while (j >= 0 && l[j] > key) {
            l[j + 1] = l[j];
            --j;
        }
        l[j + 1] = key;
    }

    int mid = l_size / 2;
    if (l_size % 2 == 1) {
        return (float)l[mid];
    }
    return ((float)l[mid - 1] + (float)l[mid]) / 2.0f;
}

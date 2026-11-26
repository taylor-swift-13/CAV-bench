#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (Permutation : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import Coq.Sorting.Permutation */

int *malloc_int_array(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           (exists ys, IntArray::full(__return, n, ys))
*/
;

int *p037_sort_even(int *l, int l_size)
/*@ With (xs: list Z)
    Require 0 <= l_size &&
            l_size < INT_MAX &&
            Zlength(xs) == l_size &&
            IntArray::full(l, l_size, xs)
    Ensure IntArray::full(l, l_size, xs) &&
           ((__return == 0) ||
            (exists ys evens_in evens_out,
                Zlength(ys) == l_size &&
                Zlength(evens_in) == (l_size + 1) / 2 &&
                Zlength(evens_out) == (l_size + 1) / 2 &&
                (forall (k: Z),
                    (0 <= k && k < (l_size + 1) / 2) =>
                    evens_in[k] == xs[2 * k]) &&
                (forall (k: Z),
                    (0 <= k && k < (l_size + 1) / 2) =>
                    evens_out[k] == ys[2 * k]) &&
                (forall (k: Z),
                    (0 <= k && 2 * k + 1 < l_size) =>
                    ys[2 * k + 1] == xs[2 * k + 1]) &&
                (forall (k: Z),
                    (0 <= k && k + 1 < (l_size + 1) / 2) =>
                    evens_out[k] <= evens_out[k + 1]) &&
                Permutation(evens_in, evens_out) &&
                IntArray::full(__return, l_size, ys)))
*/
{
    int *out;
    int even_count;

    out = malloc_int_array(l_size);
    if (out == 0) {
        return 0;
    }

    for (int i = 0; i < l_size; ++i) {
        out[i] = l[i];
    }

    even_count = (l_size + 1) / 2;
    for (int i = 1; i < even_count; ++i) {
        int key = out[2 * i];
        int j = i - 1;

        while (j >= 0 && out[2 * j] > key) {
            out[2 * (j + 1)] = out[2 * j];
            --j;
        }
        out[2 * (j + 1)] = key;
    }

    return out;
}

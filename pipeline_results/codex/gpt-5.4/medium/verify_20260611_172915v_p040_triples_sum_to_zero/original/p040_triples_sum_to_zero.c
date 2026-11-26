/*
p040_triples_sum_to_zero takes a vector of integers as an input.
it returns true if there are three distinct elements in the vector that
sum to zero, and false otherwise.

>>> p040_triples_sum_to_zero({1, 3, 5, 0})
false
>>> p040_triples_sum_to_zero({1, 3, -2, 1})
true
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p040_triples_sum_to_zero(int *l, int l_size)
/*@ With xs
    Require
        0 <= l_size && l_size < INT_MAX &&
        Zlength(xs) == l_size &&
        IntArray::full(l, l_size, xs) &&
        (forall (idx: Z),
            (0 <= idx && idx < l_size) =>
            -715827882 <= xs[idx] && xs[idx] <= 715827882)
    Ensure
        IntArray::full(l, l_size, xs) &&
        (__return == 0 || __return == 1) &&
        (__return == 1 =>
            exists i j k,
                0 <= i && i < j && j < k && k < l_size &&
                xs[i] + xs[j] + xs[k] == 0) &&
        (__return == 0 =>
            forall i j k,
                (0 <= i && i < j && j < k && k < l_size) =>
                xs[i] + xs[j] + xs[k] != 0)
*/
{
    int i;
    int j;
    int k;

    for (i = 0; i < l_size; i++) {
        for (j = i + 1; j < l_size; j++) {
            for (k = j + 1; k < l_size; k++) {
                if (l[i] + l[j] + l[k] == 0) {
                    return 1;
                }
            }
        }
    }
    return 0;
}

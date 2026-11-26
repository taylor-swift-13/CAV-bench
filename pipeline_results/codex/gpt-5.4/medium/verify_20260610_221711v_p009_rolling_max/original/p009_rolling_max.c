/*
From a given vector of integers, generate a vector of rolling maximum element found until given moment
in the sequence. Output is written into pre-allocated array `out` of the same size.
>>> p009_rolling_max({1, 2, 3, 2, 3, 4, 2}, out)
out = {1, 2, 3, 3, 3, 4, 4}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int *p009_rolling_max(int *numbers, int numbers_size, int *out, int out_size)
/*@ With (numbers_lv: list Z)
    Require
        0 <= numbers_size &&
        numbers_size < INT_MAX &&
        out_size == numbers_size &&
        Zlength(numbers_lv) == numbers_size &&
        IntArray::full(numbers, numbers_size, numbers_lv) *
        IntArray::undef_full(out, out_size)
    Ensure
        exists out_lv,
            Zlength(out_lv) == numbers_size &&
            (forall (i: Z),
                (0 <= i && i < numbers_size) =>
                ((exists j, 0 <= j && j <= i && out_lv[i] == numbers_lv[j]) &&
                 (forall (j: Z), (0 <= j && j <= i) => numbers_lv[j] <= out_lv[i]))) &&
            __return == out &&
            IntArray::full(numbers, numbers_size, numbers_lv) *
            IntArray::full(out, out_size, out_lv)
*/
{
    int i;
    int max = -2147483648;

    for (i = 0; i < numbers_size; ++i) {
        if (numbers[i] > max) {
            max = numbers[i];
        }
        out[i] = max;
    }

    return out;
}

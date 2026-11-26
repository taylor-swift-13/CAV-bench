/*
Insert a number "delimeter" between every two consecutive elements of input vector `numbers`.
>>> p005_intersperse({}, 4)
{}
>>> p005_intersperse({1, 2, 3}, 4)
{1, 4, 2, 4, 3}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_5_output: list Z -> Z -> list Z) */
/*@ Import Coq Require Import p005_intersperse */

void p005_intersperse(const int *numbers, int numbers_size, int delimeter, int *out)
/*@ With lv (numbers0: Z) (numbers_size0: Z) (delimeter0: Z) (out0: Z)
    Require
        numbers == numbers0 &&
        numbers_size == numbers_size0 &&
        delimeter == delimeter0 &&
        out == out0 &&
        0 <= numbers_size0 &&
        2 * numbers_size0 <= INT_MAX + 1 &&
        Zlength(lv) == numbers_size0 &&
        IntArray::full(numbers, numbers_size, lv) *
        IntArray::undef_full(out, Zlength(problem_5_output(lv, delimeter0)))
    Ensure
        IntArray::full(numbers0, numbers_size0, lv) *
        IntArray::full(out0,
                       Zlength(problem_5_output(lv, delimeter0)),
                       problem_5_output(lv, delimeter0))
*/
{
    int k = 0;
    if (numbers_size == 0) {
        return;
    }

    out[k] = numbers[0];
    k = k + 1;

    int i;

    for (i = 1; i < numbers_size; i++) {
        out[k] = delimeter;
        k = k + 1;
        out[k] = numbers[i];
        k = k + 1;
    }
}

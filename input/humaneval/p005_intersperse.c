#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

/*@ Extern Coq (intersperse_list: list Z -> Z -> list Z)
               (intersperse_size: Z -> Z) */
/*@ Import Coq Require Import p005_intersperse */

void p005_intersperse(const int *numbers, int numbers_size, int delimeter,
         int *out)
/*@ With l
    Require 0 <= numbers_size && 2 * numbers_size - 1 <= INT_MAX &&
            Zlength(l) == numbers_size &&
            IntArray::full(numbers, numbers_size, l) *
            IntArray::undef_full(out, intersperse_size(numbers_size))
    Ensure
            IntArray::full(numbers, numbers_size, l) *
            IntArray::full(out, intersperse_size(numbers_size), intersperse_list(l, delimeter))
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

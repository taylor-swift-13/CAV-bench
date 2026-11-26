#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int *p009_rolling_max(int *numbers, int numbers_size, int *out, int out_size)
/*@ With l
    Require 0 <= numbers_size && numbers_size < INT_MAX &&
            out_size == numbers_size &&
            IntArray::full(numbers, numbers_size, l) *
            IntArray::undef_full(out, out_size)
    Ensure exists l_out,
             Zlength(l_out) == numbers_size &&
             (forall (i: Z), (0 <= i && i < numbers_size) =>
               (exists j, 0 <= j && j <= i && l_out[i] == l[j]) &&
               (forall (j: Z), (0 <= j && j <= i) => l[j] <= l_out[i])) &&
             __return == out &&
             IntArray::full(numbers, numbers_size, l) *
             IntArray::full(out, out_size, l_out)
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

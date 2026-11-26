#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

int *p009_rolling_max(int *numbers, int numbers_size, int *out, int out_size)
/*@ With (numbers_l : list Z)
    Require
      0 <= numbers_size && numbers_size < INT_MAX &&
      out_size == numbers_size &&
      Zlength(numbers_l) == numbers_size &&
      IntArray::full(numbers, numbers_size, numbers_l) *
      IntArray::undef_full(out, out_size)
    Ensure
      __return == out &&
      exists out_l,
        Zlength(out_l) == numbers_size &&
        (forall (i : Z),
          (0 <= i && i < numbers_size) =>
          ((exists (j : Z),
              0 <= j && j <= i &&
              out_l[i] == numbers_l[j]) &&
           (forall (j : Z),
              (0 <= j && j <= i) =>
              numbers_l[j] <= out_l[i]))) &&
        IntArray::full(numbers, numbers_size, numbers_l) *
        IntArray::full(out, out_size, out_l)
 */
{
    int i;
    int max = -2147483648;

    for (i = 0; i < numbers_size; ++i) {
        if (numbers[i] > max) max = numbers[i];
        out[i] = max;
    }

    return out;
}

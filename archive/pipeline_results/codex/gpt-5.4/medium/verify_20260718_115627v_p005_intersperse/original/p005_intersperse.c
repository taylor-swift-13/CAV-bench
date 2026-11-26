#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"

void p005_intersperse(const int *numbers, int numbers_size, int delimeter, int *out)
/*@ With (numbers_l : list Z) (out_len : Z)
    Require
      0 <= numbers_size && numbers_size <= 1073741824 &&
      Zlength(numbers_l) == numbers_size &&
      ((numbers_size == 0 && out_len == 0) ||
       (0 < numbers_size && out_len == 2 * numbers_size - 1)) &&
      IntArray::full(numbers, numbers_size, numbers_l) *
      IntArray::undef_full(out, out_len)
    Ensure
      IntArray::full(numbers, numbers_size, numbers_l) *
      exists out_l,
        Zlength(out_l) == out_len &&
        (forall (i : Z),
          (0 <= i && i < numbers_size) =>
          out_l[2 * i] == numbers_l[i]) &&
        (forall (i : Z),
          (0 <= i && i + 1 < numbers_size) =>
          out_l[2 * i + 1] == delimeter) &&
        IntArray::full(out, out_len, out_l)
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

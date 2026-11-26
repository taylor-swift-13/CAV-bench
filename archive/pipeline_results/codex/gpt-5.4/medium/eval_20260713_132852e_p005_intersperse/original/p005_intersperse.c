#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

void p005_intersperse(const int *numbers, int numbers_size, int delimeter, int *out)
/*@ With (l: list Z)
    Require 0 <= numbers_size && numbers_size <= 1073741824 && Zlength(l) == numbers_size &&
            ((numbers_size == 0 &&
              IntArray::full(numbers, numbers_size, l) * IntArray::undef_full(out, 0)) ||
             (0 < numbers_size &&
              IntArray::full(numbers, numbers_size, l) * IntArray::undef_full(out, 2 * numbers_size - 1)))
    Ensure (numbers_size == 0 &&
            IntArray::full(numbers, numbers_size, l) * IntArray::full(out, 0, nil)) ||
           (0 < numbers_size &&
            exists res,
              Zlength(res) == 2 * numbers_size - 1 &&
              (forall (i: Z), (0 <= i && i < numbers_size) => Znth(2 * i, res, 0) == Znth(i, l, 0)) &&
              (forall (i: Z), (0 <= i && i < numbers_size - 1) => Znth(2 * i + 1, res, 0) == delimeter) &&
              IntArray::full(numbers, numbers_size, l) * IntArray::full(out, 2 * numbers_size - 1, res))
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

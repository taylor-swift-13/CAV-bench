/*
Return maximum element in the vector.
>>> p035_max_element({1, 2, 3})
3
>>> p035_max_element({5, 3, -5, 2, -3, 3, 9, 0, 123, 1, -10})
123
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

int p035_max_element(int *l, int l_size)
/*@ With input_l
    Require
        0 < l_size && l_size < INT_MAX &&
        l_size == Zlength(input_l) &&
        (forall (k: Z), (0 <= k && k < l_size) => (-10000 <= Znth(k, input_l, 0) && Znth(k, input_l, 0) <= INT_MAX)) &&
        IntArray::full(l, l_size, input_l)
    Ensure
        (exists (k: Z), 0 <= k && k < l_size && __return == Znth(k, input_l, 0)) &&
        (forall (k: Z), (0 <= k && k < l_size) => Znth(k, input_l, 0) <= __return) &&
        IntArray::full(l, l_size, input_l)
*/
{
    int max = -10000;
    int i;

    for (i = 0; i < l_size; i++) {
        if (max < l[i]) {
            max = l[i];
        }
    }
    return max;
}

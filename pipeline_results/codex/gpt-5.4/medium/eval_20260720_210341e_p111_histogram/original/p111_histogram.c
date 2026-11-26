#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
      (space_or_lowercase_string : list Z -> Prop)
      (histogram_result : list Z -> list Z -> list Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p111_histogram */

int p111_histogram(char *test, char *keys, int *values)
/*@ With str
    Require
      space_or_lowercase_string(str) &&
      Zlength(str) < INT_MAX &&
      (forall (k : Z), (0 <= k && k < Zlength(str)) => Znth(k, str, 0) != 0) &&
      CharArray::full(test, Zlength(str) + 1, app(str, cons(0, nil))) *
      CharArray::undef_full(keys, 256) *
      IntArray::undef_full(values, 256)
    Ensure
      exists keys_l values_l,
        histogram_result(str, keys_l, values_l, __return) &&
        CharArray::full(test, Zlength(str) + 1, app(str, cons(0, nil))) *
        CharArray::full(keys, 256, keys_l) *
        IntArray::full(values, 256, values_l)
 */
{
    int count[256] = {0};
    int max = 0;
    int size = 0;

    for (int i = 0; i < 256; i++) {
        keys[i] = 0;
        values[i] = 0;
    }

    for (int i = 0; test[i] != '\0'; i++) {
        if (test[i] != ' ') {
            unsigned char ch = (unsigned char)test[i];
            count[ch] += 1;
            if (count[ch] > max) {
                max = count[ch];
            }
        }
    }

    for (int ch = 0; ch < 256; ch++) {
        if (count[ch] == max && max > 0) {
            keys[size] = (char)ch;
            values[size] = count[ch];
            size += 1;
        }
    }
    return size;
}

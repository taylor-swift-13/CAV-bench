#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (string_sequence_chars : Z -> list Z) */

/*@ Import Coq Require Import p015_string_sequence */

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *p015_string_sequence(int n)
/*@ Require 0 <= n && n <= 178956969
    Ensure __return != 0 &&
           Zlength(string_sequence_chars(n)) + 1 <= 12 * (n + 1) + 1 &&
           (forall (k: Z), (0 <= k && k < Zlength(string_sequence_chars(n))) =>
               Znth(k, string_sequence_chars(n), 0) != 0) &&
           CharArray::full(__return,
                           Zlength(string_sequence_chars(n)) + 1,
                           app(string_sequence_chars(n), cons(0, nil))) *
           CharArray::undef_seg(__return,
                                Zlength(string_sequence_chars(n)) + 1,
                                12 * (n + 1) + 1)
*/
{
    int cap = 12 * (n + 1) + 1;
    char *out = malloc_char_array(cap);
    int k = 0;
    int i = 1;

    out[0] = 48;
    k = 1;

    {
        int t = 0;
        int digits = 0;
        int j = 0;
        int fill = 0;

        for (i = 1; i <= n; i++) {
            t = i;
            digits = 0;

            while (t > 0) {
                digits = digits + 1;
                t = t / 10;
            }

            out[k] = 32;
            k = k + 1;

            for (j = 0; j < digits; j++) {
                out[k + j] = 0;
            }

            t = i;
            fill = digits;

            while (t > 0) {
                fill = fill - 1;
                out[k + fill] = 48 + (t % 10);
                t = t / 10;
            }

            k = k + digits;
        }
    }

    out[k] = 0;

    return out;
}

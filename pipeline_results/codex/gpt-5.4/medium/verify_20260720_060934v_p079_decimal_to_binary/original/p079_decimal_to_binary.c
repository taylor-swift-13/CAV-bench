#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.humaneval.p079_decimal_to_binary */

/*@ Extern Coq (decimal_binary_digits : Z -> list Z)
               (decimal_to_binary_chars : Z -> list Z)
*/

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *p079_decimal_to_binary(int decimal)
/*@ Require 0 <= decimal
    Ensure __return != 0 &&
           CharArray::full(__return,
                           Zlength(decimal_to_binary_chars(decimal)),
                           decimal_to_binary_chars(decimal))
*/
{
    if (decimal == 0) {
        char *out_zero = malloc_char_array(6);
        out_zero[0] = 100;
        out_zero[1] = 98;
        out_zero[2] = 48;
        out_zero[3] = 100;
        out_zero[4] = 98;
        out_zero[5] = 0;
        return out_zero;
    } else {
        int orig = decimal;
        int x = decimal;
        int bits = 0;
        int total = 0;
        int i = 0;
        int num = decimal;
        char *out = 0;

        while (x > 0) {
            bits = bits + 1;
            x = x / 2;
        }

        total = bits;
        out = malloc_char_array(total + 5);

        out[0] = 100;
        out[1] = 98;
        i = 0;

        while (i < total) {
            out[i + 2] = 0;
            i = i + 1;
        }

        out[total + 4] = 0;
        out[total + 3] = 98;
        out[total + 2] = 100;
        i = total + 5;

        while (num > 0) {
            bits = bits - 1;
            out[bits + 2] = 48 + (num % 2);
            num = num / 2;
        }
        return out;
    }
}

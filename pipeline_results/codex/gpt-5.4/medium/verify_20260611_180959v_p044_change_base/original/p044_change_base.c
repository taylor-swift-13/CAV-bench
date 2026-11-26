/*
Change numerical base of input number x to base.
return string representation after the conversion.
base numbers are less than 10.
>>> p044_change_base(8, 3)
"22"
>>> p044_change_base(8, 2)
"1000"
>>> p044_change_base(7, 2)
"111"
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (p044_change_base_spec : Z -> Z -> list Z -> Prop) */
/*@ Import Coq Require Import p044_change_base */

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char* p044_change_base(int x, int base)
/*@ With digits
    Require 0 <= x && 2 <= base && base < 10
    Ensure __return != 0 &&
           p044_change_base_spec(x, base, digits) &&
           (forall (k: Z), (0 <= k && k < Zlength(digits)) => Znth(k, digits, 0) != 0) &&
           CharArray::full(__return, Zlength(digits) + 1, app(digits, cons(0, nil)))
*/
{
    if (x == 0) {
        char *out0 = malloc_char_array(2);
        out0[0] = 48;
        out0[1] = 0;
        return out0;
    } else {
        int digits = 0;
        int t = x;
        int total = 0;
        char *out = 0;
        int i = 0;

        while (t > 0) {
            digits = digits + 1;
            t = t / base;
        }

        total = digits;
        out = malloc_char_array(total + 1);

        for (i = 0; i <= total; i++) {
            out[i] = 0;
        }

        while (x > 0) {
            digits = digits - 1;
            out[digits] = 48 + (x % base);
            x = x / base;
        }
        return out;
    }
}

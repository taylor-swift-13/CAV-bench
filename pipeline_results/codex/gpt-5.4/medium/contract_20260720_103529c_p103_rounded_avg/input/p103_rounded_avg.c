#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (binary_digits_for : Z -> list Z -> Prop) */
/*@ Extern Coq (rounded_avg_value : Z -> Z -> Z) */
/*@ Extern Coq (rounded_avg_result : Z -> Z -> list Z -> Prop) */

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *p103_rounded_avg(int n, int m)
/*@ With out
    Require 1 <= n && 1 <= m && n + m <= INT_MAX
    Ensure rounded_avg_result(n, m, out) &&
           0 < Zlength(out) && Zlength(out) < INT_MAX &&
           (forall (k: Z), (0 <= k && k < Zlength(out)) => Znth(k, out, 0) != 0) &&
           CharArray::full(__return, Zlength(out) + 1, app(out, cons(0, nil)))
*/
{
    if (n > m) {
        char *out_neg = malloc_char_array(3);
        out_neg[0] = 45;
        out_neg[1] = 49;
        out_neg[2] = 0;
        return out_neg;
    } else {
        int num = (n + m) / 2;
        int orig = num;
        int digits = 0;
        int t = num;
        int total = 0;
        int i = 0;
        char *out = 0;

        while (t > 0) {
            digits = digits + 1;
            t = t / 2;
        }

        total = digits;
        out = malloc_char_array(total + 1);

        for (i = 0; i <= total; i++) {
            out[i] = 0;
        }

        while (num > 0) {
            digits = digits - 1;
            out[digits] = 48 + (num % 2);
            num = num / 2;
        }
        return out;
    }
}

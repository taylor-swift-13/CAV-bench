#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (digit_sum_decimal : Z -> Z) */
/*@ Extern Coq (binary_chars_of_nonneg : Z -> list Z) */

/*@ Import Coq Require Import SimpleC.EE.humaneval.p084_solve */

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *p084_solve(int N)
/*@ With bits
    Require 0 <= N && N <= 10000
    Ensure bits == binary_chars_of_nonneg(digit_sum_decimal(N)) &&
           1 <= Zlength(bits) && Zlength(bits) <= 6 &&
           (forall (k: Z), (0 <= k && k < Zlength(bits)) =>
              (Znth(k, bits, 0) == 48 || Znth(k, bits, 0) == 49)) &&
           (forall (k: Z), (0 <= k && k < Zlength(bits)) =>
              Znth(k, bits, 0) != 0) &&
           __return != 0 &&
           CharArray::full(__return, Zlength(bits) + 1, app(bits, cons(0, nil)))
*/
{
    if (N == 0) {
        char *out_zero = malloc_char_array(2);
        out_zero[0] = 48;
        out_zero[1] = 0;
        return out_zero;
    } else {
        int x = N;
        int sum = 0;
        int num = 0;
        int bits = 0;
        int t = 0;
        int total = 0;
        int i = 0;
        char *out = 0;

        while (x > 0) {
            sum = sum + (x % 10);
            x = x / 10;
        }

        if (sum == 0) {
            char *out_zero = malloc_char_array(2);
            out_zero[0] = 48;
            out_zero[1] = 0;
            return out_zero;
        }

        num = sum;
        t = num;

        while (t > 0) {
            bits = bits + 1;
            t = t / 2;
        }

        total = bits;
        out = malloc_char_array(total + 1);

        for (i = 0; i <= total; i++) {
            out[i] = 0;
        }

        while (num > 0) {
            bits = bits - 1;
            out[bits] = 48 + (num % 2);
            num = num / 2;
        }
        return out;
    }
}

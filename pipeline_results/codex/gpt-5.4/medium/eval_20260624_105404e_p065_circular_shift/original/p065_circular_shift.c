#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (CircularShiftString : Z -> Z -> list Z -> Prop) */
/*@ Import Coq Require Import p065_circular_shift */

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

char *p065_circular_shift(int x, int shift)
/*@ With s len
    Require 0 <= x && 0 <= shift
    Ensure __return != 0 &&
           CircularShiftString(x, shift, s) &&
           Zlength(s) == len &&
           1 <= len &&
           len <= 10 &&
           (forall (k: Z), (0 <= k && k < len) => Znth(k, s, 0) != 0) &&
           CharArray::full(__return, len + 1, app(s, cons(0, nil)))
*/
{
    char buf[64];
    char *out;
    int n = 0;
    int tmp = 0;
    int i = 0;
    int fill = 0;

    if (x == 0) {
        buf[0] = 48;
        buf[1] = 0;
        n = 1;
    } else {
        tmp = x;

        while (tmp > 0) {
            n = n + 1;
            tmp = tmp / 10;
        }

        for (i = 0; i <= n; i++) {
            buf[i] = 0;
        }

        tmp = x;
        fill = n;

        while (tmp > 0) {
            fill = fill - 1;
            buf[fill] = 48 + (tmp % 10);
            tmp = tmp / 10;
        }
    }

    out = malloc_char_array(n + 1);

    if (n < shift) {
        for (i = 0; i < n; i++) {
            out[i] = buf[n - 1 - i];
        }
    } else {
        for (i = 0; i < n; i++) {
            int src = n - shift + i;
            if (src >= n) {
                src = src - n;
            }
            out[i] = buf[src];
        }
    }

    out[n] = 0;
    return out;
}

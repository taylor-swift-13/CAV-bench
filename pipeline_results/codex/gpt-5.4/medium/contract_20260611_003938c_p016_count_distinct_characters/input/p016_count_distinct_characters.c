#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (count_distinct_case_insensitive : list Z -> Z) */
/*@ Import Coq Require Import SimpleC.EE.humaneval.p016_count_distinct_characters */

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p016_count_distinct_characters(char *str)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(str, n + 1, app(l, cons(0, nil)))
    Ensure __return == count_distinct_case_insensitive(l) &&
           CharArray::full(str, n + 1, app(l, cons(0, nil)))
*/
{
    int n = strlen(str);
    int count = 0;
    int i;

    for (i = 0; i < n; i++) {
        int c = str[i];
        int seen = 0;
        int j;

        if (c >= 65 && c <= 90) {
            c = c + 32;
        }

        for (j = 0; j < i; j++) {
            int d = str[j];
            if (d >= 65 && d <= 90) {
                d = d + 32;
            }
            if (d == c) {
                seen = 1;
            }
        }

        if (seen == 0) {
            count = count + 1;
        }
    }
    return count;
}

#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (bored_count : list Z -> Z) */

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

int p091_is_bored(char *S)
/*@ With s n
    Require 0 <= n && n < INT_MAX &&
            Zlength(s) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, s, 0) != 0) &&
            CharArray::full(S, n + 1, app(s, cons(0, nil)))
    Ensure __return == bored_count(s) &&
           CharArray::full(S, n + 1, app(s, cons(0, nil)))
*/
{
    int i;
    int isstart = 1;
    int isi = 0;
    int sum = 0;
    int n = strlen(S);

    for (i = 0; i < n; i++) {
        int chr = S[i];
        if (chr == 32 && isi == 1) {
            isi = 0;
            sum += 1;
        }
        if (chr == 73 && isstart == 1) {
            isi = 1;
        } else {
            isi = 0;
        }
        if (chr != 32) {
            isstart = 0;
        }
        if (chr == 46 || chr == 63 || chr == 33) {
            isstart = 1;
        }
    }
    return sum;
}

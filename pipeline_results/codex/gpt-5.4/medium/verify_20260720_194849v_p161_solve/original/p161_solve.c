#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (UpperAlpha : Z -> Prop)
    (LowerAlpha : Z -> Prop)
    (EnglishLetter : Z -> Prop)
    (HasEnglishLetter : list Z -> Prop)
    (SwapCaseString : list Z -> list Z -> Prop)
    (ReverseString : list Z -> list Z -> Prop)
    (P161SolveOutput : list Z -> list Z -> Prop)
*/

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

char *p161_solve(char *s)
/*@ With s_chars n
    Require 0 <= n && n + 1 < INT_MAX &&
            Zlength(s_chars) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, s_chars, 0) != 0) &&
            CharArray::full(s, n + 1, app(s_chars, cons(0, nil)))
    Ensure exists out_chars,
             P161SolveOutput(s_chars, out_chars) &&
             CharArray::full(__return, Zlength(out_chars) + 1, app(out_chars, cons(0, nil))) *
             CharArray::full(s, n + 1, app(s_chars, cons(0, nil)))
*/
{
    int i;
    int n = strlen(s);
    int has_letter = 0;
    char *out = malloc_char_array(n + 1);

    for (i = 0; i < n; i++) {
        int w = s[i];
        if ((w >= 65 && w <= 90) || (w >= 97 && w <= 122)) {
            has_letter = 1;
        }
    }

    if (has_letter == 1) {
        for (i = 0; i < n; i++) {
            int w = s[i];
            if (w >= 65 && w <= 90) {
                w = w + 32;
            } else if (w >= 97 && w <= 122) {
                w = w - 32;
            }
            out[i] = w;
        }
    } else {
        for (i = 0; i < n; i++) {
            out[i] = s[n - 1 - i];
        }
    }
    out[n] = 0;
    return out;
}

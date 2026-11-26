#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (FixSpacesOutput : list Z -> list Z -> Prop) */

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

char *p140_fix_spaces(char *text)
/*@ With text_chars n
    Require 0 <= n && n + 1 < INT_MAX &&
            Zlength(text_chars) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, text_chars, 0) != 0) &&
            CharArray::full(text, n + 1, app(text_chars, cons(0, nil)))
    Ensure exists out_chars,
             0 <= Zlength(out_chars) &&
             Zlength(out_chars) <= n &&
             (forall (k: Z), (0 <= k && k < Zlength(out_chars)) => Znth(k, out_chars, 0) != 0) &&
             FixSpacesOutput(text_chars, out_chars) &&
             CharArray::full(__return, Zlength(out_chars) + 1, app(out_chars, cons(0, nil))) *
             CharArray::full(text, n + 1, app(text_chars, cons(0, nil)))
*/
{
    int n = strlen(text);
    char *out = malloc_char_array(n + 1);
    int k = 0;
    int spacelen = 0;
    int i;

    for (i = 0; i < n; i++) {
        int c = text[i];
        if (c == 32) {
            spacelen = spacelen + 1;
        } else {
            if (spacelen == 1) {
                out[k] = 95;
                k = k + 1;
            } else if (spacelen == 2) {
                out[k] = 95;
                k = k + 1;
                out[k] = 95;
                k = k + 1;
            } else if (spacelen > 2) {
                out[k] = 45;
                k = k + 1;
            }
            spacelen = 0;
            out[k] = c;
            k = k + 1;
        }
    }

    if (spacelen == 1) {
        out[k] = 95;
        k = k + 1;
    } else if (spacelen == 2) {
        out[k] = 95;
        k = k + 1;
        out[k] = 95;
        k = k + 1;
    } else if (spacelen > 2) {
        out[k] = 45;
        k = k + 1;
    }

    out[k] = 0;
    return out;
}

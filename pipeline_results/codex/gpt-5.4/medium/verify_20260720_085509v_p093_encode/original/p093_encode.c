#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
    (EncodeInputChars : list Z -> Prop)
    (encode_char : Z -> Z)
    (EncodedString : list Z -> list Z -> Prop)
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

char *p093_encode(char *message)
/*@ With message_chars n
    Require 0 <= n && n + 1 < INT_MAX &&
            Zlength(message_chars) == n &&
            EncodeInputChars(message_chars) &&
            CharArray::full(message, n + 1, app(message_chars, cons(0, nil)))
    Ensure exists encoded_chars,
             Zlength(encoded_chars) == n &&
             EncodedString(message_chars, encoded_chars) &&
             CharArray::full(__return, n + 1, app(encoded_chars, cons(0, nil))) *
             CharArray::full(message, n + 1, app(message_chars, cons(0, nil)))
*/
{
    int n = strlen(message) /*@ where l = message_chars, n = n */;
    char *out = malloc_char_array(n + 1);
    int i;

    for (i = 0; i < n; i++) {
        int w = message[i];
        if (w >= 97 && w <= 122) {
            w = w - 32;
        } else if (w >= 65 && w <= 90) {
            w = w + 32;
        }
        if (w == 65 || w == 69 || w == 73 || w == 79 || w == 85 ||
            w == 97 || w == 101 || w == 105 || w == 111 || w == 117) {
            w = w + 2;
        }
        out[i] = w;
    }
    out[n] = 0;
    return out;
}

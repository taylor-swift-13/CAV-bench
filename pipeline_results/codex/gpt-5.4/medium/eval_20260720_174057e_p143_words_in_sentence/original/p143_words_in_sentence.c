#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p143_words_in_sentence */

/*@ Extern Coq (SentenceChars : list Z -> Prop)
               (PrimeLenResult : Z -> Z -> Prop)
               (PrimeFilteredSentence : list Z -> list Z -> Prop)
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

int is_prime_len(int len)
/*@ Require 0 <= len && len < INT_MAX
    Ensure PrimeLenResult(len, __return)
*/;

int is_prime_len(int len)
{
    int j;
    int composite = 0;
    if (len < 2) {
        return 0;
    }

    for (j = 2; j < len; j++) {
        if (len % j == 0) {
            composite = 1;
        }
    }

    if (composite == 1) {
        return 0;
    }
    return 1;
}

char *p143_words_in_sentence(char *sentence)
/*@ With l n
    Require 0 <= n && n <= 100 &&
            Zlength(l) == n &&
            SentenceChars(l) &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(sentence, n + 1, app(l, cons(0, nil)))
    Ensure exists out,
             __return != 0 &&
             PrimeFilteredSentence(l, out) &&
             CharArray::full(sentence, n + 1, app(l, cons(0, nil))) *
             CharArray::full(__return, Zlength(out) + 1, app(out, cons(0, nil))) *
             CharArray::undef_seg(__return, Zlength(out) + 1, n + 2)
*/;

char *p143_words_in_sentence(char *sentence)
{
    int n = strlen(sentence);
    char *out = malloc_char_array(n + 2);
    int out_len = 0;
    int i = 0;

    while (i < n) {
        while (i < n && sentence[i] == 32) {
            i = i + 1;
        }

        if (i < n) {
            int start = i;

            while (i < n && sentence[i] != 32) {
                i = i + 1;
            }

            int word_len = i - start;
            int prime = is_prime_len(word_len);
            if (prime == 1) {
                int k;
                if (out_len > 0) {
                    out[out_len] = 32;
                    out_len = out_len + 1;
                }

                for (k = 0; k < word_len; k++) {
                    out[out_len] = sentence[start + k];
                    out_len = out_len + 1;
                }
            }
        }
    }

    out[out_len] = 0;
    return out;
}

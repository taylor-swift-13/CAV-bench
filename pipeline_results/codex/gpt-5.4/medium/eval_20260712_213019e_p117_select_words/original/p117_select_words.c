#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"
#include "char_array_def.h"

/*@ Extern Coq (PtrArray::undef_full : Z -> Z -> Assertion)
               (store_string : Z -> list Z -> Assertion)
               (valid_string : list Z -> Prop)
               (string_length : list Z -> Z)
               (LettersAndSpaces : list Z -> Prop)
               (strchr_spec : list Z -> Z -> Z -> Z -> Prop)
               (SelectWordsRowsSpec : list Z -> Z -> list (list Z) -> Prop)
*/

/*@ Import Coq Require Import SimpleC.StdLib.string_lib */
/*@ Import Coq Require Import p117_select_words */

/*@ include strategies "ptr_array2.strategies" */
/*@ include strategies "string.strategies" */

typedef struct {
    char **data;
    int size;
} StrArray;

int strlen(const char *s)
/*@ With str
    Require valid_string(str) &&
            string_length(str) < INT_MAX &&
            store_string(s, str)
    Ensure __return == string_length(str) &&
           store_string(s, str)
*/;

char *strchr(const char *s, int c)
/*@ With str
    Require valid_string(str) &&
            0 <= c && c <= 127 &&
            string_length(str) < INT_MAX &&
            store_string(s, str)
    Ensure strchr_spec(str, c, __return, s) &&
           store_string(s, str)
*/;

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 &&
           PtrArray::undef_full(__return, size)
*/;

char *malloc_char_array(int size)
/*@ Require 0 < size && size < INT_MAX && emp
    Ensure __return != 0 &&
           CharArray::undef_full(__return, size)
*/;

StrArray p117_select_words(const char *s, int n)
/*@ With chars
    Require valid_string(chars) &&
            LettersAndSpaces(chars) &&
            0 <= n && n < INT_MAX &&
            string_length(chars) < INT_MAX &&
            store_string(s, chars)
    Ensure exists data_ptr rows,
             0 <= Zlength(rows) &&
             Zlength(rows) <= string_length(chars) &&
             SelectWordsRowsSpec(chars, n, rows) &&
             store(&(__return->data), char **, data_ptr) *
             store(&(__return->size), int, Zlength(rows)) *
             CharPtrArray2::full(data_ptr, Zlength(rows), rows) *
             store_string(s, chars)
*/
{
    const char *vowels = "aeiouAEIOU";
    int len = strlen(s);
    int start = -1;
    int numc = 0;
    int count = 0;
    int i;
    StrArray out;

    for (i = 0; i <= len; i++) {
        if (i == len || s[i] == ' ') {
            if (start >= 0 && numc == n) {
                count++;
            }
            start = -1;
            numc = 0;
        } else {
            if (start < 0) {
                start = i;
            }
            if (strchr(vowels, (int)s[i]) == (void *)0) {
                numc++;
            }
        }
    }

    out.size = count;
    out.data = malloc_char_ptr_array(count);

    start = -1;
    numc = 0;
    count = 0;
    for (i = 0; i <= len; i++) {
        if (i == len || s[i] == ' ') {
            if (start >= 0 && numc == n) {
                int word_len = i - start;
                char *word = malloc_char_array(word_len + 1);
                int j;

                for (j = 0; j < word_len; j++) {
                    word[j] = s[start + j];
                }
                word[word_len] = '\0';
                out.data[count] = word;
                count++;
            }
            start = -1;
            numc = 0;
        } else {
            if (start < 0) {
                start = i;
            }
            if (strchr(vowels, (int)s[i]) == (void *)0) {
                numc++;
            }
        }
    }

    return out;
}

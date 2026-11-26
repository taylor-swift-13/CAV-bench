/*
Input to this function is a string representing musical notes in a special ASCII format.
Your task is to parse this string && return vector of integers corresponding to how many beats does each
note last.

Here is a legend:
"o" - whole note, lasts four beats
"o|" - half note, lasts two beats
".|" - quarter note, lasts one beat

>>> p017_parse_music("o o| .| o| o| .| .| .| .| o o")
{4, 2, 1, 2, 2, 1, 1, 1, 1, 4, 4}
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
    int *data;
    int size;
} IntArray;

/*@ Extern Coq (parse_music_spec : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p017_parse_music */

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return -> data)) *
           undef_data_at(&(__return -> size))
*/;

int *malloc_int_array(int size)
/*@ Require size >= 0 && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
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

IntArray *p017_parse_music(char *music_string)
/*@ With l n
    Require
        0 <= n && n < INT_MAX - 1 &&
        Zlength(l) == n &&
        (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
        CharArray::full(music_string, n + 1, app(l, cons(0, nil)))
    Ensure
        exists data beats,
            parse_music_spec(l, beats) &&
            0 <= Zlength(beats) &&
            Zlength(beats) <= n + 1 &&
            __return != 0 &&
            __return -> data == data &&
            __return -> size == Zlength(beats) &&
            IntArray::full(data, Zlength(beats), beats) *
            IntArray::undef_seg(data, Zlength(beats), n + 1) *
            CharArray::full(music_string, n + 1, app(l, cons(0, nil)))
*/
{
    IntArray *out = malloc_int_array_struct();
    int n = strlen(music_string);
    out->size = 0;
    out->data = malloc_int_array(n + 1);
    int *data = out->data;
    int state = 0;
    int i;

    for (i = 0; i < n; i++) {
        if (music_string[i] == 32) {
            if (state == 1) {
                data[out->size] = 4;
                out->size = out->size + 1;
            } else if (state == 2) {
                data[out->size] = 2;
                out->size = out->size + 1;
            } else if (state == 4) {
                data[out->size] = 1;
                out->size = out->size + 1;
            }
            state = 0;
        } else {
            if (state == 0 && music_string[i] == 111) {
                state = 1;
            } else if (state == 0 && music_string[i] == 46) {
                state = 3;
            } else if (state == 1 && music_string[i] == 124) {
                state = 2;
            } else if (state == 3 && music_string[i] == 124) {
                state = 4;
            } else {
                state = 5;
            }
        }
    }

    if (state == 1) {
        data[out->size] = 4;
        out->size = out->size + 1;
    } else if (state == 2) {
        data[out->size] = 2;
        out->size = out->size + 1;
    } else if (state == 4) {
        data[out->size] = 1;
        out->size = out->size + 1;
    }

    return out;
}

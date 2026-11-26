/*
Input is a space-delimited string of numerals from "zero" to "nine".
Return the string with numbers sorted from smallest to largest.
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_19_input : list Z -> list Z -> Prop) */
/*@ Extern Coq (problem_19_output : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import p019_sort_numbers */

void *malloc(int size)
/*@ With size0
    Require
        size == size0 &&
        0 < size0 && size0 < INT_MAX &&
        emp
    Ensure
        (__return == 0 && emp) ||
        (exists bytes,
            Zlength(bytes) == size0 &&
            CharArray::full(__return, size0, bytes))
*/;

int strlen(char *s)
/*@ With l n
    Require
        0 <= n && n < INT_MAX &&
        Zlength(l) == n &&
        (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
        CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure
        __return == n &&
        CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

char *p019_sort_numbers(const char *numbers)
/*@ With l digits input_len
    Require
        0 <= input_len && input_len < INT_MAX &&
        Zlength(l) == input_len &&
        (forall (k: Z), (0 <= k && k < input_len) => Znth(k, l, 0) != 0) &&
        problem_19_input(l, digits) &&
        CharArray::full(numbers, input_len + 1, app(l, cons(0, nil)))
    Ensure
        CharArray::full(numbers, input_len + 1, app(l, cons(0, nil))) *
        ((__return == 0 && emp) ||
         (exists out_l,
             problem_19_output(l, out_l) &&
             CharArray::full(__return, Zlength(out_l) + 1, app(out_l, cons(0, nil)))))
*/
{
    int count[10];
    int n = strlen((char *)numbers) /*@ where l = l, n = input_len */;
    int i;
    char *out;
    int out_pos = 0;
    int first = 1;

    for (i = 0; i < 10; i++) {
        count[i] = 0;
    }

    i = 0;
    while (i < n) {
        int d;
        char c = numbers[i];

        if (c == 'z') {
            d = 0;
            i += 4;
        } else if (c == 'o') {
            d = 1;
            i += 3;
        } else if (c == 't') {
            if (numbers[i + 1] == 'w') {
                d = 2;
                i += 3;
            } else {
                d = 3;
                i += 5;
            }
        } else if (c == 'f') {
            if (numbers[i + 1] == 'o') {
                d = 4;
                i += 4;
            } else {
                d = 5;
                i += 4;
            }
        } else if (c == 's') {
            if (numbers[i + 1] == 'i') {
                d = 6;
                i += 3;
            } else {
                d = 7;
                i += 5;
            }
        } else if (c == 'e') {
            d = 8;
            i += 5;
        } else {
            d = 9;
            i += 4;
        }

        count[d] += 1;
        if (i < n) {
            i += 1;
        }
    }

    out = (char *)malloc(n + 1) /*@ where size0 = n + 1 */;
    if (out == 0) {
        return 0;
    }

    for (i = 0; i < 10; i++) {
        int j;
        for (j = 0; j < count[i]; j++) {
            if (!first) {
                out[out_pos] = ' ';
                out_pos += 1;
            }
            if (i == 0) {
                out[out_pos] = 'z';
                out[out_pos + 1] = 'e';
                out[out_pos + 2] = 'r';
                out[out_pos + 3] = 'o';
                out_pos += 4;
            } else if (i == 1) {
                out[out_pos] = 'o';
                out[out_pos + 1] = 'n';
                out[out_pos + 2] = 'e';
                out_pos += 3;
            } else if (i == 2) {
                out[out_pos] = 't';
                out[out_pos + 1] = 'w';
                out[out_pos + 2] = 'o';
                out_pos += 3;
            } else if (i == 3) {
                out[out_pos] = 't';
                out[out_pos + 1] = 'h';
                out[out_pos + 2] = 'r';
                out[out_pos + 3] = 'e';
                out[out_pos + 4] = 'e';
                out_pos += 5;
            } else if (i == 4) {
                out[out_pos] = 'f';
                out[out_pos + 1] = 'o';
                out[out_pos + 2] = 'u';
                out[out_pos + 3] = 'r';
                out_pos += 4;
            } else if (i == 5) {
                out[out_pos] = 'f';
                out[out_pos + 1] = 'i';
                out[out_pos + 2] = 'v';
                out[out_pos + 3] = 'e';
                out_pos += 4;
            } else if (i == 6) {
                out[out_pos] = 's';
                out[out_pos + 1] = 'i';
                out[out_pos + 2] = 'x';
                out_pos += 3;
            } else if (i == 7) {
                out[out_pos] = 's';
                out[out_pos + 1] = 'e';
                out[out_pos + 2] = 'v';
                out[out_pos + 3] = 'e';
                out[out_pos + 4] = 'n';
                out_pos += 5;
            } else if (i == 8) {
                out[out_pos] = 'e';
                out[out_pos + 1] = 'i';
                out[out_pos + 2] = 'g';
                out[out_pos + 3] = 'h';
                out[out_pos + 4] = 't';
                out_pos += 5;
            } else {
                out[out_pos] = 'n';
                out[out_pos + 1] = 'i';
                out[out_pos + 2] = 'n';
                out[out_pos + 3] = 'e';
                out_pos += 4;
            }
            first = 0;
        }
    }

    out[out_pos] = '\0';
    return out;
}

#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (CharPtrArray2::full : Z -> Z -> list (list Z) -> Assertion)
               (CharPtrArray2::missing_i : Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
               (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (Zlength: {A} -> list A -> Z)
               (replace_Znth: {A} -> Z -> A -> list A -> list A)
               (odd_count_rows : list (list Z) -> list (list Z))
*/

/*@ include strategies "ptr_array2.strategies" */
/*@ include strategies "char_array.strategies" */
/*@ Import Coq Require Import p113_odd_count */

typedef struct {
    char **data;
    int size;
} StrArray;

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

void *malloc(unsigned long size)
/*@ Require 0 < size && size <= INT_MAX
    Ensure __return != 0
*/;

StrArray p113_odd_count(char **lst, int lst_size)
/*@ With rows
    Require 0 <= lst_size && lst_size <= INT_MAX / 8 &&
            Zlength(rows) == lst_size &&
            (forall (i: Z),
                (0 <= i && i < lst_size) =>
                (1 <= Zlength(Znth(i, rows, nil)) &&
                 Zlength(Znth(i, rows, nil)) <= INT_MAX &&
                 Znth(Zlength(Znth(i, rows, nil)) - 1, Znth(i, rows, nil), 0) == 0 &&
                 (forall (j: Z),
                     (0 <= j && j < Zlength(Znth(i, rows, nil)) - 1) =>
                     (48 <= Znth(j, Znth(i, rows, nil), 0) &&
                      Znth(j, Znth(i, rows, nil), 0) <= 57)))) &&
            CharPtrArray2::full(lst, lst_size, rows)
    Ensure exists ret_data,
           __return.size == lst_size &&
           ret_data == __return.data &&
           CharPtrArray2::full(lst, lst_size, rows) *
           CharPtrArray2::full(ret_data, lst_size, odd_count_rows(rows))
*/
{
    StrArray out;

    out.size = lst_size;
    if (lst_size == 0) {
        out.data = (char **)0;
        return out;
    }

    out.data = (char **)malloc((unsigned long)lst_size * sizeof(char *));

    for (int i = 0; i < lst_size; ++i) {
        int odd_count = 0;
        int in_len = strlen(lst[i]);
        char digit_buf[16];
        int digit_count = 0;
        int out_len = 0;
        int digit_pos = 0;
        int write_pos = 0;
        int value = odd_count;

        for (int j = 0; j < in_len; ++j) {
            char ch = lst[i][j];
            if (((ch - '0') & 1) == 1) {
                odd_count += 1;
            }
        }

        value = odd_count;
        do {
            digit_buf[digit_count] = (char)('0' + (value % 10));
            digit_count += 1;
            value /= 10;
        } while (value > 0);

        out_len = 52 + 4 * digit_count;

        out.data[i] = (char *)malloc((unsigned long)(out_len + 1));

        out.data[i][write_pos] = 't'; write_pos += 1;
        out.data[i][write_pos] = 'h'; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 'n'; write_pos += 1;
        out.data[i][write_pos] = 'u'; write_pos += 1;
        out.data[i][write_pos] = 'm'; write_pos += 1;
        out.data[i][write_pos] = 'b'; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = 'r'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 'o'; write_pos += 1;
        out.data[i][write_pos] = 'f'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 'o'; write_pos += 1;
        out.data[i][write_pos] = 'd'; write_pos += 1;
        out.data[i][write_pos] = 'd'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = 'l'; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = 'm'; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = 'n'; write_pos += 1;
        out.data[i][write_pos] = 't'; write_pos += 1;
        out.data[i][write_pos] = 's'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;

        for (digit_pos = digit_count - 1; digit_pos >= 0; --digit_pos) {
            out.data[i][write_pos] = digit_buf[digit_pos];
            write_pos += 1;
        }

        out.data[i][write_pos] = 'n'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 't'; write_pos += 1;
        out.data[i][write_pos] = 'h'; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 's'; write_pos += 1;
        out.data[i][write_pos] = 't'; write_pos += 1;
        out.data[i][write_pos] = 'r'; write_pos += 1;

        for (digit_pos = digit_count - 1; digit_pos >= 0; --digit_pos) {
            out.data[i][write_pos] = digit_buf[digit_pos];
            write_pos += 1;
        }

        out.data[i][write_pos] = 'n'; write_pos += 1;
        out.data[i][write_pos] = 'g'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;

        for (digit_pos = digit_count - 1; digit_pos >= 0; --digit_pos) {
            out.data[i][write_pos] = digit_buf[digit_pos];
            write_pos += 1;
        }

        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 'o'; write_pos += 1;
        out.data[i][write_pos] = 'f'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;
        out.data[i][write_pos] = 't'; write_pos += 1;
        out.data[i][write_pos] = 'h'; write_pos += 1;
        out.data[i][write_pos] = 'e'; write_pos += 1;
        out.data[i][write_pos] = ' '; write_pos += 1;

        for (digit_pos = digit_count - 1; digit_pos >= 0; --digit_pos) {
            out.data[i][write_pos] = digit_buf[digit_pos];
            write_pos += 1;
        }

        out.data[i][write_pos] = 'n'; write_pos += 1;
        out.data[i][write_pos] = 'p'; write_pos += 1;
        out.data[i][write_pos] = 'u'; write_pos += 1;
        out.data[i][write_pos] = 't'; write_pos += 1;
        out.data[i][write_pos] = '.'; write_pos += 1;
        out.data[i][write_pos] = '\0';
    }

    return out;
}

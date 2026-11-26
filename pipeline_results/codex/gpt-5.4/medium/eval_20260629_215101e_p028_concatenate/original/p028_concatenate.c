/*
Concatenate a vector of strings into one newly allocated string.
Examples:
p028_concatenate({}, 0) -> "".
p028_concatenate({"a", "b", "c"}, 3) -> "abc".
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (CharPtrArray2::full : Z -> Z -> list (list Z) -> Assertion)
               (Znth : {A} -> Z -> list A -> A -> A)
               (Zlength : {A} -> list A -> Z)
               (store_string : Z -> list Z -> Assertion)
               (all_ascii : list Z -> Prop)
               (valid_string : list Z -> Prop)
               (string_length : list Z -> Z)
               (row_payload_28 : list Z -> list Z)
               (concatenate_rows_28 : list (list Z) -> list Z)
*/
/*@ Import Coq Require Import p028_concatenate */

int strlen(char *s)
/*@ With str
    Require valid_string(str) && string_length(str) < INT_MAX && store_string(s, str)
    Ensure __return == string_length(str) && store_string(s, str)
*/
;

char *malloc_char_array(int n)
/*@ Require n > 0 && n < INT_MAX && emp
    Ensure __return != 0 && CharArray::undef_full(__return, n)
*/
;

char *memcpy(char *dest, char *src, int n)
/*@ With bytes
    Require all_ascii(bytes) && Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) * CharArray::full(src, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) * CharArray::full(src, n, bytes)
*/
;

char *p028_concatenate(char **strings, int strings_size)
/*@ With rows
    Require
      0 <= strings_size && strings_size < INT_MAX &&
      Zlength(rows) == strings_size &&
      (forall (k: Z), (0 <= k && k < strings_size) =>
          Znth(k, rows, nil) == app(row_payload_28(Znth(k, rows, nil)), cons(0, nil)) &&
          valid_string(row_payload_28(Znth(k, rows, nil))) &&
          all_ascii(row_payload_28(Znth(k, rows, nil))) &&
          string_length(row_payload_28(Znth(k, rows, nil))) < INT_MAX) &&
      valid_string(concatenate_rows_28(rows)) &&
      string_length(concatenate_rows_28(rows)) + 1 < INT_MAX &&
      CharPtrArray2::full(strings, strings_size, rows)
    Ensure
      store_string(__return, concatenate_rows_28(rows)) &&
      CharPtrArray2::full(strings, strings_size, rows)
*/
{
    int total = 1;
    char *out;
    int k = 0;

    for (int i = 0; i < strings_size; i++) total += strlen(strings[i]);
    out = malloc_char_array(total);
    if (out == 0) return 0;
    for (int i = 0; i < strings_size; i++) {
        int len = strlen(strings[i]);
        memcpy(out + k, strings[i], len);
        k += len;
    }
    out[k] = 0;
    return out;
}

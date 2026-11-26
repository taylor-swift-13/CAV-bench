#include "verification_stdlib.h"
#include "verification_list.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

void *malloc(unsigned long size);
char *strstr(const char *haystack, const char *needle);

/*@ Extern Coq (FilterBySubstringRows : list (list Z) -> list Z -> list (list Z) -> Prop) */
/*@ Import Coq Require Import p007_filter_by_substring */

typedef struct StrArray {
    char **data;
    int size;
} StrArray;

StrArray p007_filter_by_substring(char **strings, int strings_size, const char *substring)
/*@ With (rows : list (list Z)) (needle : list Z)
    Require
      0 <= strings_size &&
      Zlength(rows) == strings_size &&
      (forall (k : Z),
        (0 <= k && k < strings_size) =>
        (0 < Zlength(Znth(k, rows, nil)) &&
         Zlength(Znth(k, rows, nil)) <= INT_MAX &&
         Znth(Zlength(Znth(k, rows, nil)) - 1, Znth(k, rows, nil), 0) == 0)) &&
      (forall (k : Z) (i : Z),
        (0 <= k && k < strings_size &&
         0 <= i && i < Zlength(Znth(k, rows, nil)) - 1) =>
        (Znth(i, Znth(k, rows, nil), 0) != 0)) &&
      valid_string(needle) &&
      string_length(needle) < INT_MAX &&
      CharPtrArray2::full(strings, strings_size, rows) *
      store_string(substring, needle)
    Ensure
      CharPtrArray2::full(strings, strings_size, rows) *
      store_string(substring, needle) &&
      exists (filtered_rows : list (list Z)),
        FilterBySubstringRows(rows, needle, filtered_rows)
*/
{
    StrArray out;
    out.size = 0;
    out.data = (char **)malloc((unsigned long)strings_size * sizeof(char *));
    if (out.data == (void *)0) {
        return out;
    }
    for (int i = 0; i < strings_size; i++) {
        if (strstr(strings[i], substring) != (void *)0) {
            out.data[out.size++] = strings[i];
        }
    }
    return out;
}

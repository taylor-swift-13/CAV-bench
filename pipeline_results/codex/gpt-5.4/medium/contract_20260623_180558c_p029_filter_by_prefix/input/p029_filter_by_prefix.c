#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

struct StrArray {
    char **data;
    int size;
};

/*@ Extern Coq
    (PtrArray::full : Z -> Z -> list Z -> Assertion)
    (store_string : Z -> list Z -> Assertion)
    (StringPool : list Z -> list (list Z) -> Assertion)
    (FilteredPtrsByPrefix : list Z -> list (list Z) -> list Z -> list Z -> Prop)
*/

char **malloc_ptr_array(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           (exists slots,
             Zlength(slots) == n &&
             PtrArray::full(__return, n, slots))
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

struct StrArray p029_filter_by_prefix(char **strings, int strings_size, char *prefix)
/*@ With string_ptrs strings_chars prefix_chars prefix_len
    Require 0 <= strings_size && strings_size < INT_MAX &&
            0 <= prefix_len && prefix_len < INT_MAX &&
            Zlength(string_ptrs) == strings_size &&
            Zlength(strings_chars) == strings_size &&
            Zlength(prefix_chars) == prefix_len &&
            (forall (k: Z), (0 <= k && k < prefix_len) => Znth(k, prefix_chars, 0) != 0) &&
            PtrArray::full(strings, strings_size, string_ptrs) *
            StringPool(string_ptrs, strings_chars) *
            CharArray::full(prefix, prefix_len + 1, app(prefix_chars, cons(0, nil)))
    Ensure (((__return -> data) == 0 &&
            (__return -> size) == 0 &&
            PtrArray::full(strings, strings_size, string_ptrs) *
            StringPool(string_ptrs, strings_chars) *
            CharArray::full(prefix, prefix_len + 1, app(prefix_chars, cons(0, nil)))) ||
           (exists out_ptrs tail_slots,
             0 <= (__return -> size) &&
             (__return -> size) <= strings_size &&
             Zlength(out_ptrs) == (__return -> size) &&
             Zlength(tail_slots) == strings_size - (__return -> size) &&
             FilteredPtrsByPrefix(string_ptrs, strings_chars, prefix_chars, out_ptrs) &&
             PtrArray::full((__return -> data), strings_size, app(out_ptrs, tail_slots)) *
             PtrArray::full(strings, strings_size, string_ptrs) *
             StringPool(string_ptrs, strings_chars) *
             CharArray::full(prefix, prefix_len + 1, app(prefix_chars, cons(0, nil))))
*/
{
    struct StrArray out;
    char **out_data;
    int out_size;
    int plen;
    int i;

    plen = strlen(prefix);
    out_data = malloc_ptr_array(strings_size);
    if (out_data == (char **)0) {
        out.data = (char **)0;
        out.size = 0;
        return out;
    }

    out_size = 0;
    for (i = 0; i < strings_size; ++i) {
        char *current;
        int j;
        int matches;

        current = strings[i];
        j = 0;
        matches = 1;
        while (j < plen) {
            if (current[j] != prefix[j]) {
                matches = 0;
                break;
            }
            ++j;
        }
        if (matches) {
            out_data[out_size] = current;
            out_size = out_size + 1;
        }
    }

    out.data = out_data;
    out.size = out_size;
    return out;
}

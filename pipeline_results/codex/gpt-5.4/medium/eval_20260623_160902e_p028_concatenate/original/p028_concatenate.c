#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (all_nonzero : list Z -> Prop)
               (concat_strings : list (list Z) -> list Z)
               (StringPool : list Z -> list (list Z) -> Assertion)
 */

char *malloc_char_array(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           CharArray::undef_full(__return, n)
*/
;

int strlen(char *s)
/*@ With (l: list Z) n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/
;

char *p028_concatenate(char **strings, int strings_size)
/*@ With ptrs strs
    Require 0 <= strings_size &&
            strings_size < INT_MAX &&
            Zlength(ptrs) == strings_size &&
            Zlength(strs) == strings_size &&
            Zlength(concat_strings(strs)) < INT_MAX &&
            PtrArray::full(strings, strings_size, ptrs) *
            StringPool(ptrs, strs)
    Ensure (__return == 0 &&
            PtrArray::full(strings, strings_size, ptrs) *
            StringPool(ptrs, strs)) ||
           (__return != 0 &&
            Zlength(concat_strings(strs)) < INT_MAX &&
            all_nonzero(concat_strings(strs)) &&
            CharArray::full(__return,
                            Zlength(concat_strings(strs)) + 1,
                            app(concat_strings(strs), cons(0, nil))) *
            PtrArray::full(strings, strings_size, ptrs) *
            StringPool(ptrs, strs))
*/
{
    int total = 1;
    char *out;
    int k = 0;
    int i;

    for (i = 0; i < strings_size; i++) {
        total += strlen(strings[i]);
    }

    out = malloc_char_array(total);
    if (out == (void *)0) {
        return (void *)0;
    }

    for (i = 0; i < strings_size; i++) {
        int j = 0;
        while (strings[i][j] != '\0') {
            out[k] = strings[i][j];
            k++;
            j++;
        }
    }

    out[k] = '\0';
    return out;
}

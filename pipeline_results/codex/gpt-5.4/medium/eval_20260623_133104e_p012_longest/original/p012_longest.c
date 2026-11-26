#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Import Coq Require Import p012_longest */

/*@ Extern Coq (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (StringAt : list (list Z) -> Z -> list Z)
               (CStringBytes : list Z -> Prop)
               (WellFormedStringList : list (list Z) -> Prop)
               (StringBuffers : list Z -> list (list Z) -> Assertion)
               (IsFirstLongestIndex : list (list Z) -> Z -> Prop)
*/

int strlen(char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(l, cons(0, nil)))
*/;

const char *p012_longest(const char **strings, int strings_size)
/*@ With ptrs strs
    Require 0 <= strings_size &&
            strings_size == Zlength(ptrs) &&
            strings_size == Zlength(strs) &&
            WellFormedStringList(strs) &&
            PtrArray::full(strings, strings_size, ptrs) *
            StringBuffers(ptrs, strs)
    Ensure ((strings_size == 0 && __return == 0) ||
            (exists i,
                IsFirstLongestIndex(strs, i) &&
                __return == Znth(i, ptrs, 0))) &&
           PtrArray::full(strings, strings_size, ptrs) *
           StringBuffers(ptrs, strs)
*/
{
    if (strings_size <= 0) {
        return (const char *)0;
    }

    const char *out = strings[0];
    int best = strlen((char *)strings[0])
        /*@ where l = StringAt(strs, 0), n = Zlength(StringAt(strs, 0)) */;

    for (int i = 1; i < strings_size; ++i) {
        int len = strlen((char *)strings[i])
            /*@ where l = StringAt(strs, i), n = Zlength(StringAt(strs, i)) */;
        if (len > best) {
            best = len;
            out = strings[i];
        }
    }

    return out;
}

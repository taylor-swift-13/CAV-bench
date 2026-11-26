#include "verification_stdlib.h"
#include "verification_list.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (strchr_spec : Z -> list Z -> Z -> Z -> Prop)
               (ReverseDeleteRowsSpec : list Z -> list Z -> list (list Z) -> Prop)
 */
/*@ Import Coq Require Import p112_reverse_delete */

typedef struct {
    char **data;
    int size;
} StrArray;

int strlen(const char *s)
/*@ With src n
    Require 0 <= n && n < INT_MAX &&
            Zlength(src) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, src, 0) != 0) &&
            CharArray::full(s, n + 1, app(src, cons(0, nil)))
    Ensure __return == n &&
           CharArray::full(s, n + 1, app(src, cons(0, nil)))
*/;

char *strchr(const char *s, int c)
/*@ With src n
    Require 0 <= n && n < INT_MAX &&
            Zlength(src) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, src, 0) != 0) &&
            CharArray::full(s, n + 1, app(src, cons(0, nil)))
    Ensure CharArray::full(s, n + 1, app(src, cons(0, nil))) &&
           strchr_spec(s, src, c, __return)
*/;

char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           PtrArray::undef_full(__return, size)
*/;

char *malloc_char_array(int n)
/*@ Require 0 < n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           CharArray::undef_full(__return, n)
*/;

void free_char_ptr_array(char **p, int size)
/*@ Require 0 <= size && size < INT_MAX &&
            ((p == 0 && emp) || PtrArray::undef_full(p, size))
    Ensure emp
*/;

void free_char_array(char *p, int n)
/*@ With bytes
    Require 0 < n && n < INT_MAX &&
            ((p == 0 && emp) ||
             CharArray::undef_full(p, n) ||
             (Zlength(bytes) == n &&
              CharArray::full(p, n, bytes)))
    Ensure emp
*/;

StrArray p112_reverse_delete(const char *s, const char *c)
/*@ With src del ns nc
    Require 0 <= ns && ns < INT_MAX &&
            0 <= nc && nc < INT_MAX &&
            Zlength(src) == ns &&
            Zlength(del) == nc &&
            (forall (k: Z), (0 <= k && k < ns) => Znth(k, src, 0) != 0) &&
            (forall (k: Z), (0 <= k && k < nc) => Znth(k, del, 0) != 0) &&
            CharArray::full(s, ns + 1, app(src, cons(0, nil))) *
            CharArray::full(c, nc + 1, app(del, cons(0, nil)))
    Ensure CharArray::full(s, ns + 1, app(src, cons(0, nil))) *
           CharArray::full(c, nc + 1, app(del, cons(0, nil))) *
           ((store(&(__return->data), char **, 0) *
             store(&(__return->size), int, 0)) ||
            (exists rows result_data,
               result_data != 0 &&
               ReverseDeleteRowsSpec(src, del, rows) &&
               store(&(__return->data), char **, result_data) *
               store(&(__return->size), int, 2) *
               CharPtrArray2::full(result_data, 2, rows)))
*/
{
    StrArray out;
    int n;
    int i;
    int k;
    int j;
    int pal;
    char *filtered;
    char *verdict;
    char **result;

    out.data = (void *)0;
    out.size = 0;

    n = strlen(s);
    k = 0;
    for (i = 0; i < n; i++) {
        if (strchr(c, s[i]) == (void *)0) {
            k++;
        }
    }

    filtered = malloc_char_array(k + 1);
    result = malloc_char_ptr_array(2);
    if (filtered == (void *)0 || result == (void *)0) {
        free_char_array(filtered, k + 1);
        free_char_ptr_array(result, 2);
        return out;
    }

    j = 0;
    for (i = 0; i < n; i++) {
        if (strchr(c, s[i]) == (void *)0) {
            filtered[j] = s[i];
            j++;
        }
    }
    filtered[j] = 0;

    pal = 1;
    for (i = 0; i < j / 2; i++) {
        if (filtered[i] != filtered[j - 1 - i]) {
            pal = 0;
            break;
        }
    }

    if (pal) {
        verdict = malloc_char_array(5);
    } else {
        verdict = malloc_char_array(6);
    }
    if (verdict == (void *)0) {
        free_char_array(filtered, j + 1);
        free_char_ptr_array(result, 2);
        return out;
    }

    if (pal) {
        verdict[0] = 84;
        verdict[1] = 114;
        verdict[2] = 117;
        verdict[3] = 101;
        verdict[4] = 0;
    } else {
        verdict[0] = 70;
        verdict[1] = 97;
        verdict[2] = 108;
        verdict[3] = 115;
        verdict[4] = 101;
        verdict[5] = 0;
    }

    result[0] = filtered;
    result[1] = verdict;
    out.data = result;
    out.size = 2;
    return out;
}

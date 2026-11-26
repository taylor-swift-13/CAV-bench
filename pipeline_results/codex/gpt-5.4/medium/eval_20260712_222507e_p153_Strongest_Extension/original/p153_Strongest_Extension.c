#include "verification_stdlib.h"
#include "verification_list.h"
#include "char_array_def.h"
#include "ptr_array2_def.h"

/*@ Import Coq Require Import SimpleC.StdLib.string_lib */
/*@ Import Coq Require Import p153_Strongest_Extension */

/*@ Extern Coq (store_string : Z -> list Z -> Assertion)
               (all_ascii : list Z -> Prop)
               (valid_string : list Z -> Prop)
               (c_string : list Z -> list Z)
               (string_length : list Z -> Z)
               (StrongestExtensionResult : list Z -> list (list Z) -> Z -> list Z -> Prop)
*/

/*@ include strategies "string.strategies" */

int strlen(const char *s)
/*@ With str
    Require valid_string(str) &&
            string_length(str) < INT_MAX &&
            store_string(s, str)
    Ensure __return == string_length(str) &&
           store_string(s, str)
*/;

char *malloc(int n)
/*@ Require 0 <= n && n < INT_MAX && emp
    Ensure (__return == 0 && emp) ||
           (__return != 0 && CharArray::undef_full(__return, n))
*/;

char *memcpy(char *dest, const char *src, int n)
/*@ With bytes
    Require all_ascii(bytes) &&
            Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) *
            CharArray::seg(src, 0, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) *
           CharArray::seg(src, 0, n, bytes)
*/;

char *p153_Strongest_Extension(const char *class_name, char **extensions, int extensions_size)
/*@ With class_str ext_rows ext_strs
    Require
      1 <= extensions_size && extensions_size < INT_MAX &&
      valid_string(class_str) &&
      all_ascii(class_str) &&
      string_length(class_str) < INT_MAX &&
      Zlength(ext_rows) == extensions_size &&
      Zlength(ext_strs) == extensions_size &&
      (forall (k: Z),
         (0 <= k && k < extensions_size) =>
           (valid_string(Znth(k, ext_strs, nil)) &&
            all_ascii(Znth(k, ext_strs, nil)) &&
            string_length(Znth(k, ext_strs, nil)) < INT_MAX &&
            string_length(class_str) + string_length(Znth(k, ext_strs, nil)) + 2 < INT_MAX &&
            Znth(k, ext_rows, nil) == c_string(Znth(k, ext_strs, nil)) &&
            Zlength(Znth(k, ext_rows, nil)) == string_length(Znth(k, ext_strs, nil)) + 1)) &&
      store_string(class_name, class_str) *
      CharPtrArray2::full(extensions, extensions_size, ext_rows)
    Ensure
      ((__return == 0) ||
       (exists out,
          StrongestExtensionResult(class_str, ext_strs, extensions_size, out) &&
          store_string(__return, out))) &&
      store_string(class_name, class_str) *
      CharPtrArray2::full(extensions, extensions_size, ext_rows)
*/
{
    const char *strongest = extensions[0];
    int max = 0;
    int i;

    for (i = 0; strongest[i] != '\0'; i++) {
        char chr = strongest[i];
        if (chr >= 65 && chr <= 90) {
            max += 1;
        }
        if (chr >= 97 && chr <= 122) {
            max -= 1;
        }
    }

    for (i = 1; i < extensions_size; i++) {
        int strength = 0;
        int j;
        for (j = 0; extensions[i][j] != '\0'; j++) {
            char chr = extensions[i][j];
            if (chr >= 65 && chr <= 90) {
                strength += 1;
            }
            if (chr >= 97 && chr <= 122) {
                strength -= 1;
            }
        }
        if (strength > max) {
            max = strength;
            strongest = extensions[i];
        }
    }

    {
        int n1 = strlen(class_name);
        int n2 = strlen(strongest);
        int total = n1 + n2 + 2;
        char *out = malloc(total);
        if (out == 0) {
            return 0;
        }
        memcpy(out, class_name, n1);
        out[n1] = '.';
        memcpy(out + n1 + 1, strongest, n2);
        out[n1 + n2 + 1] = '\0';
        return out;
    }
}

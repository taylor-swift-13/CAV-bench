#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"
#include "string.h"
#include "ptr_array2_def.h"

/*@ Extern Coq (string_cells_158 : list Z -> list (list Z) -> Assertion)
               (best_index_158 : list (list Z) -> Z -> Prop)
 */

/*@ Import Coq Require Import p158_find_max */

const char *p158_find_max(char **words, int words_size)
/*@ With ptrs strs
    Require
      0 < words_size && words_size < INT_MAX &&
      Zlength(ptrs) == words_size &&
      Zlength(strs) == words_size &&
      (forall (k: Z),
        (0 <= k && k < words_size) =>
          valid_string(Znth(k, strs, nil)) &&
          string_length(Znth(k, strs, nil)) < INT_MAX) &&
      PtrArray::full(words, words_size, ptrs) *
      string_cells_158(ptrs, strs)
    Ensure
      Zlength(ptrs) == words_size &&
      Zlength(strs) == words_size &&
      (forall (k: Z),
        (0 <= k && k < words_size) =>
          valid_string(Znth(k, strs, nil)) &&
          string_length(Znth(k, strs, nil)) < INT_MAX) &&
      (exists idx,
        best_index_158(strs, idx) &&
        __return == Znth(idx, ptrs, 0) &&
        PtrArray::full(words, words_size, ptrs) *
        string_cells_158(ptrs, strs))
*/
{
    char *max = words[0];
    int maxu = 0;

    for (int i = 0; i < words_size; i++) {
        int seen[256] = {0};
        int unique = 0;
        char *word = words[i];
        int len = strlen(word);

        for (int j = 0; j < len; j++) {
            unsigned char ch = (unsigned char)word[j];
            if (!seen[ch]) {
                seen[ch] = 1;
                unique += 1;
            }
        }

        if (unique > maxu || (unique == maxu && strcmp(word, max) < 0)) {
            max = word;
            maxu = unique;
        }
    }

    return max;
}

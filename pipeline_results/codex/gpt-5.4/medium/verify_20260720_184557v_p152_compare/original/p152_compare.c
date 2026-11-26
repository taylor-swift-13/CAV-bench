#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq
      (he_abs_spec : Z -> Z -> Prop)
      (p152_compare_prefix_len : Z -> Z -> Z)
      (p152_compare_result_model : list Z -> list Z -> list Z -> Prop)
*/

typedef struct {
    int *data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct()
/*@ Require emp
    Ensure __return != 0 &&
           undef_data_at(&(__return -> data)) *
           undef_data_at(&(__return -> size))
*/
;

int *malloc_int_array(int size)
/*@ Require 0 <= size && size < INT_MAX
    Ensure __return != 0 && IntArray::undef_full(__return, size)
*/
;

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure he_abs_spec(x, __return)
*/
;

IntArray *p152_compare(int *game, int game_size, int *guess, int guess_size)
/*@ With game_l guess_l out_l
    Require 0 <= game_size && game_size < INT_MAX &&
            0 <= guess_size && guess_size < INT_MAX &&
            Zlength(game_l) == game_size &&
            Zlength(guess_l) == guess_size &&
            (forall (i: Z),
                (0 <= i && i < p152_compare_prefix_len(game_size, guess_size)) =>
                INT_MIN < game_l[i] - guess_l[i] &&
                game_l[i] - guess_l[i] <= INT_MAX) &&
            IntArray::full(game, game_size, game_l) *
            IntArray::full(guess, guess_size, guess_l)
    Ensure exists out_data,
             __return != 0 &&
             data_at(&(__return -> data), int *, out_data) *
             data_at(&(__return -> size), int,
                     p152_compare_prefix_len(game_size@pre, guess_size@pre)) *
             IntArray::full(out_data,
                            p152_compare_prefix_len(game_size@pre, guess_size@pre),
                            out_l) *
             IntArray::full(game, game_size@pre, game_l) *
             IntArray::full(guess, guess_size@pre, guess_l) &&
             p152_compare_result_model(game_l, guess_l, out_l)
*/
{
    IntArray *out = malloc_int_array_struct();
    int n = game_size < guess_size ? game_size : guess_size;
    out->size = n;
    out->data = malloc_int_array(n);
    int *data = out->data;
    if (data == 0) {
        out->size = 0;
        return out;
    }
    int i;

    for (i = 0; i < n; i++) {
        int diff;
        int value;
        diff = game[i] - guess[i];
        value = abs(diff);
        data[i] = value;
    }
    return out;
}

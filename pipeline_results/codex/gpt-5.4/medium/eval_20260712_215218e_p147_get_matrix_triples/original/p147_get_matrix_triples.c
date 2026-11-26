#include "verification_stdlib.h"
#include "verification_list.h"

/*@ Extern Coq (get_matrix_triples_147 : Z -> Z) */
/*@ Import Coq Require Import p147_get_matrix_triples */

int p147_get_matrix_triples(int n)
/*@ Require
      0 <= n && n <= 1004
    Ensure
      0 <= __return && __return <= INT_MAX &&
      __return == get_matrix_triples_147(n)
*/
{
    int c0;
    int c1;

    c0 = (n + 1) / 3;
    c1 = n - c0;
    return c0 * (c0 - 1) * (c0 - 2) / 6 +
           c1 * (c1 - 1) * (c1 - 2) / 6;
}

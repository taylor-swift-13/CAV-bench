#include "verification_stdlib.h"
#include "char_array_def.h"

/*@ Extern Coq (p099_closest_integer_spec : list Z -> Z -> Prop) */
/*@ Import Coq Require Import humaneval.p099_closest_integer */

int he_external_round(double x)
/*@ Require emp && fp64_isFinite(x)
    Ensure INT_MIN <= __return && __return <= INT_MAX && emp
*/;

double he_external_strtod(const char *s)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(s, n + 1, app(l, cons(0, nil)))
    Ensure CharArray::full(s, n + 1, app(l, cons(0, nil))) &&
           fp64_isFinite(__return)
*/;

int p099_closest_integer(const char *value)
/*@ With l n
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            (forall (k: Z), (0 <= k && k < n) => Znth(k, l, 0) != 0) &&
            CharArray::full(value, n + 1, app(l, cons(0, nil)))
    Ensure CharArray::full(value, n + 1, app(l, cons(0, nil))) &&
           p099_closest_integer_spec(l, __return)
*/
{
  double w = he_external_strtod(value) /*@ where l = l, n = n */;
  return he_external_round(w);
}

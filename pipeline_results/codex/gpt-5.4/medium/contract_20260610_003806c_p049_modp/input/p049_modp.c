/*
Return 2^n modulo p (be aware of numerics).
>>> p049_modp(3, 5)
3
>>> p049_modp(1101, 101)
2
>>> p049_modp(0, 101)
1
>>> p049_modp(3, 11)
8
>>> p049_modp(100, 101)
1
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (modp_spec: Z -> Z -> Z -> Prop) */
/*@ Import Coq Require Import p049_modp */

int p049_modp(int n, int p)
/*@ Require
        0 <= n &&
        0 < p &&
        p <= 1073741824 &&
        emp
    Ensure
        modp_spec(n@pre, p@pre, __return) &&
        emp
*/
{
    int out = 1;
    int i;

    for (i = 0; i < n; i++) {
        out = (out * 2) % p;
    }

    return out;
}

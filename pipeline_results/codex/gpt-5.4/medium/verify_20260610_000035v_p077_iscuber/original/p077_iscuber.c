/*
Write a function that takes an integer a && returns true
if this integer is a cube of some integer number.
Examples:
p077_iscuber(1) ==> true
p077_iscuber(2) ==> false
p077_iscuber(-1) ==> true
p077_iscuber(64) ==> true
p077_iscuber(0) ==> true
p077_iscuber(180) ==> false
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (problem_77_pre: Z -> Prop)
               (problem_77_spec: Z -> bool -> Prop)
               (true: bool) (false: bool) */
/*@ Import Coq Require Import p077_iscuber */

int p077_iscuber(int a)
/*@ Require
        problem_77_pre(a)
    Ensure
        (((__return != 0) && problem_77_spec(a@pre, true)) ||
         ((__return == 0) && problem_77_spec(a@pre, false))) &&
        emp
*/
{
    int target;

    if (a < 0) {
        target = -a;
    } else {
        target = a;
    }

    if (target == 0) {
        return 1;
    }

    for (int i = 1; i <= target / i / i; i++) {
        int cube = i * i * i;
        if (cube == target) {
            return 1;
        }
    }

    return 0;
}

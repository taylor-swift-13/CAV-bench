/*
Return n-th Fibonacci number (1-indexed: p055_fib(1)=1, p055_fib(2)=1, p055_fib(3)=2, ...).
Rewritten to avoid local arrays: uses two rolling variables.
>>> p055_fib(10) = 55
>>> p055_fib(1)  = 1
>>> p055_fib(8)  = 21
*/
#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

/*@ Extern Coq (fib_seq: Z -> Z) */
/*@ Import Coq Require Import p055_fib */

int p055_fib(int n)
/*@ Require
        1 <= n && n <= 46 && emp
    Ensure
        __return == fib_seq(n) && emp
*/
{
    int a;
    int b;
    int c;
    int i;
    a = 0;
    b = 1;

    for (i = 2; i <= n; i++) {
        c = a + b;
        a = b;
        b = c;
    }
    return b;
}

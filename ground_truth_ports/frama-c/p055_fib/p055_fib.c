/*@ logic integer fib_value(integer k) = (k <= 0 ? 0 : (k <= 1 ? 1 : fib_value(k-2)+fib_value(k-1))); */
/*@ requires 1 <= n < 100;
    requires \forall integer k; 2 <= k <= n ==>
        -2147483648 <= fib_value(k-2)+fib_value(k-1) <= 2147483647;
    assigns \nothing;
    ensures \result == fib_value(n);
*/
int p055_fib(int n)
{
    int a;
    int b;
    int c;
    int i;
    a = 0;
    b = 1;
    
    /*@ loop invariant 2 <= i <= n+1;
        loop invariant a == fib_value(i-2);
        loop invariant b == fib_value(i-1);
        loop assigns i,a,b,c;
        loop variant n+1-i;
    */
    for (i = 2; i <= n; i++) {
        /*@ assert fib_value(i) == fib_value(i-2)+fib_value(i-1); */
        c = a + b;
        a = b;
        b = c;
    }
    return b;
}

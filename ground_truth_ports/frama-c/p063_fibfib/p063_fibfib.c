/*@ logic integer fib_value(integer k) = (k <= 0 ? 0 : (k <= 1 ? 0 : (k <= 2 ? 1 : fib_value(k-3)+fib_value(k-2)+fib_value(k-1)))); */
/*@ requires 0 <= n < 100;
    requires \forall integer k; 3 <= k <= n ==>
        -2147483648 <= fib_value(k-3)+fib_value(k-2) <= 2147483647 &&
        -2147483648 <= fib_value(k-3)+fib_value(k-2)+fib_value(k-1) <= 2147483647;
    assigns \nothing;
    ensures \result == fib_value(n);
*/
int p063_fibfib(int n)
{
    if (n == 0) {
        return 0;
    }
    if (n == 1) {
        return 0;
    }
    if (n == 2) {
        return 1;
    }

    int a = 0;
    int b = 0;
    int c = 1;
    int next;
    int i;

    
    /*@ loop invariant 3 <= i <= n+1;
        loop invariant a == fib_value(i-3);
        loop invariant b == fib_value(i-2);
        loop invariant c == fib_value(i-1);
        loop assigns i,a,b,c,next;
        loop variant n+1-i;
    */
    for (i = 3; i <= n; i++) {
        /*@ assert fib_value(i) == fib_value(i-3)+fib_value(i-2)+fib_value(i-1); */
        next = a + b + c;
        a = b;
        b = c;
        c = next;
    }
    return c;
}

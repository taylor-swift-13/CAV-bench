#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(str) < 2147483647;
    requires \valid(str+(0..strlen(str)));
    requires \initialized(str+(0..strlen(str)));
    requires str[strlen(str)] == 0;
    requires \forall integer j; 0 <= j < strlen(str) ==> str[j] != 0;
    assigns \nothing;
    ensures \result == strlen(str);
*/
int strlen(char *str);
/*@ predicate prime_trial(integer v) =
      2 <= v && (\forall integer d; 2 <= d && d*d <= v ==> v % d != 0);
*/
/*@ requires 0 <= strlen(str) <= 2147302921;
    requires \valid(str+(0..strlen(str)));
    requires \initialized(str+(0..strlen(str)));
    requires str[strlen(str)] == 0;
    requires \forall integer j; 0 <= j < strlen(str) ==> str[j] != 0;
    assigns \nothing;
    ensures (\result == 1) <==> prime_trial(strlen(str));
*/
int p082_prime_length(char *str)
{
    int i;
    int n = strlen(str)  ;
    if (n < 2) return 0;

     
    /*@ loop invariant 2 <= i <= 46340;
        loop invariant \forall integer d; 2 <= d < i ==> n % d != 0;
        loop invariant n == strlen(str);
        loop assigns i;
        loop variant n-i;
    */
    for (i = 2; i * i <= n; i++) {
        if (n % i == 0) return 0;
    }
    return 1;
}

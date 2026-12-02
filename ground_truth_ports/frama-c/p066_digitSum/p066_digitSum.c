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
/*@ logic integer contribution(integer k, integer x) = (65 <= x && x <= 90) ? x : 0;
    logic integer prefix{L}(char *p, integer k) =
        k <= 0 ? 0 : prefix(p,k-1) + contribution(k-1,p[k-1]);
*/
/*@ requires 0 <= strlen(s) < 2147483647;
    requires \valid(s+(0..strlen(s)));
    requires \initialized(s+(0..strlen(s)));
    requires s[strlen(s)] == 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> s[j] != 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> 0 <= s[j] <= 127;
    requires \forall integer k; 0 <= k < strlen(s) ==>
        -2147483648 <= prefix(s,k) <= 2147483647 &&
        -2147483648 <= prefix(s,k)+s[k] <= 2147483647;
    assigns \nothing;
    ensures \result == prefix(s,strlen(s));
*/
int p066_digitSum(char *s)
{
    int sum = 0;
    int n = strlen(s) ;
    int i;
    /*@ loop invariant n == strlen(s) && 0 <= i <= n;
        loop invariant sum == prefix(s,i);
        loop assigns i,sum;
        loop variant n-i;
    */
    for (i = 0; i < n; i++) {
        /*@ assert prefix(s,i+1) == prefix(s,i) + contribution(i,s[i]); */
        if (s[i] >= 65 && s[i] <= 90) {
            sum = sum + s[i];
        }
    }
    return sum;
}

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
/*@ requires 0 <= strlen(s) < 2147483647;
    requires \valid(s+(0..strlen(s)));
    requires \initialized(s+(0..strlen(s)));
    requires s[strlen(s)] == 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> s[j] != 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> 0 <= s[j] <= 127;
    assigns \nothing;
    ensures (\result == 1) <==> (3<=strlen(s) && s[0]!=s[1] &&
        (\forall integer k; 2<=k<strlen(s) ==> s[k]!=s[k-1] && s[k]!=s[k-2]));
*/
int p080_is_happy(char *s)
{
    int n = strlen(s) ;
    int i;
    if (n < 3) {
        return 0;
    }
    if (s[0] == s[1]) {
        return 0;
    }
    
    /*@ loop invariant n==strlen(s) && 3<=n && 2<=i<=n && s[0]!=s[1];
        loop invariant \forall integer k; 2<=k<i ==> s[k]!=s[k-1] && s[k]!=s[k-2];
        loop assigns i;
        loop variant n-i;
    */
    for (i = 2; i < n; i++) {
        if (s[i] == s[i - 1]) {
            return 0;
        }
        if (s[i] == s[i - 2]) {
            return 0;
        }
    }
    return 1;
}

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
/*@ logic integer contribution(integer k, integer x) = (x == 97 || x == 101 || x == 105 || x == 111 || x == 117 || x == 65 || x == 69 || x == 73 || x == 79 || x == 85) ? 1 : 0;
    logic integer prefix{L}(char *p, integer k) =
        k <= 0 ? 0 : prefix(p,k-1) + contribution(k-1,p[k-1]);
*/
/*@ requires 0 <= strlen(s) < 2147483647;
    requires \valid(s+(0..strlen(s)));
    requires \initialized(s+(0..strlen(s)));
    requires s[strlen(s)] == 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> s[j] != 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> 0 <= s[j] <= 127;
    assigns \nothing;
    ensures \result == prefix(s,strlen(s)) + (strlen(s)>0 && (s[strlen(s)-1]==121 || s[strlen(s)-1]==89) ? 1 : 0);
*/
int p064_vowels_count(char *s)
{
    int n = strlen(s) ;
    int count = 0;
    int i;
    /*@ loop invariant n == strlen(s) && 0 <= i <= n;
        loop invariant count == prefix(s,i);
        loop invariant 0 <= count <= i;
        loop assigns i,count;
        loop variant n-i;
    */
    for (i = 0; i < n; i++) {
        /*@ assert prefix(s,i+1) == prefix(s,i) + contribution(i,s[i]); */
        if (s[i] == 97 || s[i] == 101 || s[i] == 105 ||
            s[i] == 111 || s[i] == 117 ||
            s[i] == 65 || s[i] == 69 || s[i] == 73 ||
            s[i] == 79 || s[i] == 85) {
            count = count + 1;
        }
    }
    if (n > 0 && (s[n - 1] == 121 || s[n - 1] == 89)) {
        count = count + 1;
    }
    return count;
}

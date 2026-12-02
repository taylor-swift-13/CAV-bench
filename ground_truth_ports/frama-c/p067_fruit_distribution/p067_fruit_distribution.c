#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(s) < 2147483647;
    requires \valid(s+(0..strlen(s)));
    requires \initialized(s+(0..strlen(s)));
    requires s[strlen(s)] == 0;
    requires \forall integer j; 0 <= j < strlen(s) ==> s[j] != 0;
    assigns \nothing;
    ensures \result == strlen(s);
*/
int strlen(char *s);
/*@ logic integer parsed{L}(char *s,integer lo,integer hi) = hi<=lo ? 0 : 10*parsed(s,lo,hi-1)+(s[hi-1]-48); */
/*@ logic integer initial_digits{L}(char *s,integer k) = k<=0 ? 0 : (initial_digits(s,k-1)==k-1 && 48<=s[k-1]<=57 ? k : initial_digits(s,k-1)); */
/*@ requires \valid(s+(0..strlen(s))) && \initialized(s+(0..strlen(s))) && s[strlen(s)]==0;
    requires 0<=total && 1<=initial_digits(s,strlen(s)) && (initial_digits(s,strlen(s))+12)<(strlen(s)-8) && strlen(s)<2147483647;
    requires s[initial_digits(s,strlen(s))+0]==32 && s[initial_digits(s,strlen(s))+1]==97 && s[initial_digits(s,strlen(s))+2]==112 && s[initial_digits(s,strlen(s))+3]==112 && s[initial_digits(s,strlen(s))+4]==108 && s[initial_digits(s,strlen(s))+5]==101 && s[initial_digits(s,strlen(s))+6]==115 && s[initial_digits(s,strlen(s))+7]==32 && s[initial_digits(s,strlen(s))+8]==97 && s[initial_digits(s,strlen(s))+9]==110 && s[initial_digits(s,strlen(s))+10]==100 && s[initial_digits(s,strlen(s))+11]==32;
    requires s[(strlen(s)-8)+0]==32 && s[(strlen(s)-8)+1]==111 && s[(strlen(s)-8)+2]==114 && s[(strlen(s)-8)+3]==97 && s[(strlen(s)-8)+4]==110 && s[(strlen(s)-8)+5]==103 && s[(strlen(s)-8)+6]==101 && s[(strlen(s)-8)+7]==115;
    requires \forall integer k; 0<=k && k<initial_digits(s,strlen(s)) ==> (48<=s[k] && s[k]<=57);
    requires \forall integer k; 0<=k && k<=initial_digits(s,strlen(s)) ==> (0<=parsed(s,0,k) && parsed(s,0,k)<=2147483647);
    requires \forall integer k; 0<k && k<initial_digits(s,strlen(s)) ==> (parsed(s,0,k)<=214748363);
    requires \forall integer k; (initial_digits(s,strlen(s))+12)<=k && k<(strlen(s)-8) ==> (48<=s[k] && s[k]<=57);
    requires \forall integer k; (initial_digits(s,strlen(s))+12)<=k && k<=(strlen(s)-8) ==> (0<=parsed(s,(initial_digits(s,strlen(s))+12),k) && parsed(s,(initial_digits(s,strlen(s))+12),k)<=2147483647);
    requires \forall integer k; (initial_digits(s,strlen(s))+12)<k && k<(strlen(s)-8) ==> (parsed(s,(initial_digits(s,strlen(s))+12),k)<=214748363);
    requires \forall integer k; (initial_digits(s,strlen(s))<=k && k<(initial_digits(s,strlen(s))+12)) || ((strlen(s)-8)<=k && k<strlen(s)) ==> (s[k]>0 && s[k]<=127 && (s[k]<48 || 57<s[k]));
    requires -2147483648<=total-parsed(s,0,initial_digits(s,strlen(s))) && total-parsed(s,0,initial_digits(s,strlen(s)))<=2147483647;
    requires -2147483648<=total-parsed(s,0,initial_digits(s,strlen(s)))-parsed(s,(initial_digits(s,strlen(s))+12),(strlen(s)-8)) && total-parsed(s,0,initial_digits(s,strlen(s)))-parsed(s,(initial_digits(s,strlen(s))+12),(strlen(s)-8))<=2147483647;
    assigns \nothing; ensures \result==total-parsed(s,0,initial_digits(s,strlen(s)))-parsed(s,(initial_digits(s,strlen(s))+12),(strlen(s)-8));
*/
int p067_fruit_distribution(char *s, int total)
{
    int num1 = -1;
    int num2 = -1;
    int cur = -1;
    int i;
    int slen = strlen(s) ;
    /*@ loop invariant 0<=i && i<=slen && slen==strlen(s) && num1==(i<=initial_digits(s,strlen(s)) ? -1 : parsed(s,0,initial_digits(s,strlen(s)))) && num2==(i<=(strlen(s)-8) ? -1 : parsed(s,(initial_digits(s,strlen(s))+12),(strlen(s)-8)));
        loop invariant cur==((0<i && i<=initial_digits(s,strlen(s))) ? parsed(s,0,i) : (((initial_digits(s,strlen(s))+12)<i && i<=(strlen(s)-8)) ? parsed(s,(initial_digits(s,strlen(s))+12),i) : -1));
        loop assigns i,num1,num2,cur; loop variant slen-i; */
    for (i = 0; i < slen; i++) {
        int chr = s[i];
        if (chr >= 48 && chr <= 57) {
            if (cur < 0) {
                cur = 0;
            }
            cur = cur * 10 + (chr - 48);
        } else if (cur >= 0) {
            if (num1 < 0) {
                num1 = cur;
            } else if (num2 < 0) {
                num2 = cur;
            }
            cur = -1;
        }
    }
    if (cur >= 0) {
        if (num1 < 0) {
            num1 = cur;
        } else if (num2 < 0) {
            num2 = cur;
        }
    }
    if (num1 < 0) {
        num1 = 0;
    }
    if (num2 < 0) {
        num2 = 0;
    }
    return total - num1 - num2;
}

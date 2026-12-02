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
/*@ logic integer step(integer s,integer c) = s==0 ? (c==91 ? 1 : 0) : (s==1 ? (c==91 ? 2 : 1) : (s==2 ? (c==93 ? 3 : 2) : (s==3 ? (c==93 ? 4 : 3) : 4)));
    logic integer scan{L}(char* a,integer i,integer n,integer s) =
    i>=n ? s : scan(a,i+1,n,step(s,a[i])); */
/*@ requires 0<=strlen(str)<2147483647;
    requires \valid(str+(0..strlen(str))) && \initialized(str+(0..strlen(str)));
    requires str[strlen(str)]==0;
    requires \forall integer k; 0<=k<strlen(str) ==> (str[k]==91 || str[k]==93);
    assigns \nothing;
    ensures (\result==1) <==> (scan(str,0,strlen(str),0)==4);
*/
int p132_is_nested(char *str)
{
    int state = 0;
    int i;
    int n = strlen(str) ;
    /*@ loop invariant n==strlen(str) && 0<=i<=n;
        loop invariant 0<=state<=4 && scan(str,0,n,0)==scan(str,i,n,state);
        loop assigns i,state; loop variant n-i; */
    for (i = 0; i < n; i++) {
        /*@ assert scan(str,i,n,state)==scan(str,i+1,n,step(state,str[i])); */
        int chr = str[i];
        if (state == 0) {
            if (chr == 91) {
                state = 1;
            }
        } else if (state == 1) {
            if (chr == 91) {
                state = 2;
            }
        } else if (state == 2) {
            if (chr == 93) {
                state = 3;
            }
        } else if (state == 3) {
            if (chr == 93) {
                state = 4;
            }
        }
    }
    if (state == 4) {
        return 1;
    }
    return 0;
}

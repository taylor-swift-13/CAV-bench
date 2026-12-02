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
/*@ logic integer next_start(integer c,integer st) = (c==46 || c==63 || c==33 ? 1 : (c==32 ? st : 0));
    logic integer next_i(integer c,integer st) = (c==73 && st==1 ? 1 : 0);
    logic integer increment(integer c,integer prev) = (c==32 && prev==1 ? 1 : 0);
    logic integer bored{L}(char *a,integer i,integer n,integer st,integer prev) =
    i>=n ? 0 : increment(a[i],prev)+bored(a,i+1,n,next_start(a[i],st),next_i(a[i],st)); */
/*@ requires 0<=strlen(S)<2147483647;
    requires \valid(S+(0..strlen(S))) && \initialized(S+(0..strlen(S)));
    requires S[strlen(S)]==0;
    requires \forall integer k; 0<=k<strlen(S) ==> 0<S[k] && S[k]<=127;
    assigns \nothing;
    ensures \result==bored(S,0,strlen(S),1,0);
*/
int p091_is_bored(char *S)
{
    int i;
    int isstart = 1;
    int isi = 0;
    int sum = 0;
    int n = strlen(S) ;
    /*@ loop invariant n==strlen(S) && 0<=i<=n;
        loop invariant 0<=sum<=i && sum+bored(S,i,n,isstart,isi)==bored(S,0,n,1,0);
        loop assigns i,sum,isstart,isi; loop variant n-i; */
    for (i = 0; i < n; i++) {
        /*@ assert bored(S,i,n,isstart,isi)==increment(S[i],isi)+bored(S,i+1,n,next_start(S[i],isstart),next_i(S[i],isstart)); */
        int chr = S[i];
        if (chr == 32 && isi == 1) {
            isi = 0;
            sum += 1;
        }
        if (chr == 73 && isstart == 1) {
            isi = 1;
        } else {
            isi = 0;
        }
        if (chr != 32) {
            isstart = 0;
        }
        if (chr == 46 || chr == 63 || chr == 33) {
            isstart = 1;
        }
    }
    return sum;
}

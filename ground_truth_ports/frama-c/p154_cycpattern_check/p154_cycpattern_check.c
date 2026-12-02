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
/*@ logic integer rot_idx(integer s,integer k,integer m) =
    s+k<m ? s+k : s+k-m; */
/*@ logic integer matched{L}(char * a,char * b,integer m,integer pos,integer s,integer k) =
    k<=0 ? 1 : (a[pos+k-1]==b[rot_idx(s,k-1,m)] ? matched(a,b,m,pos,s,k-1) : 0); */
/*@ logic integer at_shift{L}(char * a,char * b,integer m,integer s,integer k) =
    k<=0 ? 0 : (matched(a,b,m,k-1,s,m)==1 ? 1 : at_shift(a,b,m,s,k-1)); */
/*@ logic integer some_shift{L}(char * a,char * b,integer m,integer n,integer k) =
    k<=0 ? 0 : (at_shift(a,b,m,k-1,n-m+1)==1 ? 1 : some_shift(a,b,m,n,k-1)); */
/*@ requires 0<=n && n<2147483647 && 0<=m && m<1073741823 && 0<m && m<=n && 0<=shift && shift<m && 0<=pos && pos+m<=n;
    requires \valid(a+(0..n)) && \initialized(a+(0..n));
    requires a[n]==0;
    requires \forall integer q; 0<=q<n ==> 0<a[q]<=127;
    requires \valid(b+(0..m)) && \initialized(b+(0..m));
    requires b[m]==0;
    requires \forall integer q; 0<=q<m ==> 0<b[q]<=127;
    requires \separated(a+(0..n),b+(0..m));
    assigns \nothing;
    ensures \result==matched(a,b,m,pos,shift,m);
*/
int rotation_match_at(char *a, char *b, int pos, int shift, int n, int m)
{
    int ok = 1;
    int j;
    /*@ loop invariant 0<=j && j<=m && ok==matched(a,b,m,pos,shift,j) && 0<=ok && ok<=1;
        loop assigns j,ok; loop variant m-j; */
    for (j = 0; j < m; j++) {
        /*@ assert matched(a,b,m,pos,shift,j+1)==(a[pos+j]==b[rot_idx(shift,j,m)] ? ok : 0); */
        int idx = shift + j;
        if (idx >= m) {
            idx = idx - m;
        }
        if (a[pos + j] != b[idx]) {
            ok = 0;
        }
    }
    return ok;
}
/*@ requires 0<=n && n<2147483647 && 0<=m && m<1073741823 && 0<m && m<=n && 0<=shift && shift<m;
    requires \valid(a+(0..n)) && \initialized(a+(0..n));
    requires a[n]==0;
    requires \forall integer q; 0<=q<n ==> 0<a[q]<=127;
    requires \valid(b+(0..m)) && \initialized(b+(0..m));
    requires b[m]==0;
    requires \forall integer q; 0<=q<m ==> 0<b[q]<=127;
    requires \separated(a+(0..n),b+(0..m));
    assigns \nothing;
    ensures \result==at_shift(a,b,m,shift,n-m+1);
*/
int rotation_occurs_at_shift(char *a, char *b, int shift, int n, int m)
{
    int found = 0;
    int pos;
    /*@ loop invariant 0<=pos && pos<=n-m+1 && found==at_shift(a,b,m,shift,pos) && 0<=found && found<=1;
        loop assigns pos,found; loop variant n-m+1-pos; */
    for (pos = 0; pos <= n - m; pos++) {
        /*@ assert at_shift(a,b,m,shift,pos+1)==(matched(a,b,m,pos,shift,m)==1 ? 1 : found); */
        int ok = rotation_match_at(a, b, pos, shift, n, m) ;
        if (ok == 1) {
            found = 1;
        }
    }
    return found;
}
/*@ requires 0<=strlen(a) && strlen(a)<2147483647 && 0<=strlen(b) && strlen(b)<1073741823;
    requires \valid(a+(0..strlen(a))) && \initialized(a+(0..strlen(a)));
    requires a[strlen(a)]==0;
    requires \forall integer q; 0<=q<strlen(a) ==> 0<a[q]<=127;
    requires \valid(b+(0..strlen(b))) && \initialized(b+(0..strlen(b)));
    requires b[strlen(b)]==0;
    requires \forall integer q; 0<=q<strlen(b) ==> 0<b[q]<=127;
    requires \separated(a+(0..strlen(a)),b+(0..strlen(b)));
    assigns \nothing;
    ensures (\result==1) <==> (strlen(b)==0 || (strlen(b)<=strlen(a) && some_shift(a,b,strlen(b),strlen(a),strlen(b))==1));
*/
int p154_cycpattern_check(char *a, char *b)
{
    int n0 = strlen(a) ;
    int m0 = strlen(b) ;
    if (m0 == 0) {
        return 1;
    }
    if (m0 > n0) {
        return 0;
    }
    int found = 0;
    int shift;
    /*@ loop invariant 0<=shift && shift<=strlen(b) && found==some_shift(a,b,strlen(b),strlen(a),shift) && 0<=found && found<=1 && n0==strlen(a) && m0==strlen(b) && 0<m0 && m0<=n0;
        loop assigns shift,found; loop variant strlen(b)-shift; */
    for (shift = 0; shift < m0; shift++) {
        /*@ assert some_shift(a,b,strlen(b),strlen(a),shift+1)==(at_shift(a,b,m0,shift,n0-m0+1)==1 ? 1 : found); */
        int ok = rotation_occurs_at_shift(a, b, shift, n0, m0) ;
        if (ok == 1) {
            found = 1;
        }
    }
    return found;
}

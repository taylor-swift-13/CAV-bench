int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (boolean) member(map<integer,integer> a,integer n,integer c) {
    n<=0 ? false : a[n-1]==c || member(a,n-1,c)
}
function [rec] (boolean) subset_from(map<integer,integer> a,integer k,integer n,map<integer,integer> b,integer m) {
    k>=n ? true : member(b,m,a[k]) && subset_from(a,k+1,n,b,m)
} @*/
char *strchr(char *s, int c);
/*@ spec strchr(pointer s, integer c);
    requires cn_ghost integer len; 0<=len && len<2147483647;
    take V = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(s,k)) };
    V[len]==0; each (integer k; 0<=k && k<len) {V[k]!=0};
    ensures take Wv = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(s,k)) }; Wv==V;
    (!is_null(return))==member(V,len,c);
@*/
int p054_same_chars(char *s0, char *s1)
/*@ requires cn_ghost integer n, integer m;
    n>0; m>0;
    0<=n && n<2147483647;
    take A = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s0,k)) };
    A[n]==0;
    each (integer k; 0<=k && k<n) { 0<A[k] && A[k]<=127 };
    0<=m && m<2147483647;
    take B = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(s1,k)) };
    B[m]==0;
    each (integer k; 0<=k && k<m) { 0<B[k] && B[k]<=127 };
    ensures (return==1)==(subset_from(A,0,n,B,m) && subset_from(B,0,m,A,n));
    take RA = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s0,k)) }; each (integer k; 0<=k && k<=n) { RA[k]==A[k] };
    take RB = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(s1,k)) }; each (integer k; 0<=k && k<=m) { RB[k]==B[k] };
@*/
{
    int len0 = strlen(s0 /*@ n @*/) ;
    int len1 = strlen(s1 /*@ m @*/) ;
    int i;
    for (i = 0; i < len0; i++)
    /*@ inv     {s0} unchanged;
    take RA = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s0,k)) }; RA==A;
    {s1} unchanged;
    take RB = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(s1,k)) }; RB==B;
        len0==n; len1==m; 0<=i && i<=n; subset_from(A,0,n,B,m)==subset_from(A,i,n,B,m);
    @*/
    {
        /*@ unfold subset_from(A,i,n,B,m); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        int chr = s0[i];
        char *found = strchr(s1, chr /*@ m @*/) ;
        if (found == 0) {
            return 0;
        }
    }
    /*@ unfold subset_from(A,i,n,B,m); @*/
    for (i = 0; i < len1; i++)
    /*@ inv     {s0} unchanged;
    take RA = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s0,k)) }; RA==A;
    {s1} unchanged;
    take RB = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(s1,k)) }; RB==B;
        len0==n; len1==m; 0<=i && i<=m; subset_from(B,0,m,A,n)==subset_from(B,i,m,A,n); subset_from(A,0,n,B,m);
    @*/
    {
        /*@ unfold subset_from(B,i,m,A,n); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        int chr = s1[i];
        char *found = strchr(s0, chr /*@ n @*/) ;
        if (found == 0) {
            return 0;
        }
    }
    /*@ unfold subset_from(B,i,m,A,n); @*/
    return 1;
}

int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (boolean) prefix_eq(map<integer,integer> a,map<integer,integer> b,integer start,integer j) {
    j<=0 ? true : prefix_eq(a,b,start,j-1) && a[start+j-1]==b[j-1]
}
function [rec] (integer) hits(map<integer,integer> a,map<integer,integer> b,integer k,integer m) {
    k<=0 ? 0 : hits(a,b,k-1,m)+(prefix_eq(a,b,k-1,m) ? 1 : 0)
} @*/
int p018_how_many_times(char *str, char *substring)
/*@ requires cn_ghost integer n, integer m;
    0<=n && n<2147483647;
    take A = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(str,k)) };
    A[n]==0;
    each (integer k; 0<=k && k<n) { 0<A[k] && A[k]<=127 };
    0<=m && m<2147483647;
    take B = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(substring,k)) };
    B[m]==0;
    each (integer k; 0<=k && k<m) { 0<B[k] && B[k]<=127 };
    ensures return==hits(A,B,(m==0 || n<m) ? 0 : n-m+1,m);
    take RA = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(str,k)) }; each (integer k; 0<=k && k<=n) { RA[k]==A[k] };
    take RB = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(substring,k)) }; each (integer k; 0<=k && k<=m) { RB[k]==B[k] };
@*/
{
    int out = 0;
    int i = 0;
    int j = 0;
    int ok = 0;
    int n0 = strlen(str /*@ n @*/) ;
    int m0 = strlen(substring /*@ m @*/) ;
    /*@ unfold hits(A,B,0,m); @*/
    if (n0 == 0) {
        return 0;
    }
    if (m0 == 0) {
        return 0;
    }
    if (m0 > n0) {
        return 0;
    }
    for (i = 0; i <= n0 - m0; i++)
    /*@ inv     {str} unchanged;
    take RA = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(str,k)) }; RA==A;
    {substring} unchanged;
    take RB = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(substring,k)) }; RB==B;
        n0==n; m0==m; 0<m && m<=n;
        0<=out && out<=i; out==hits(A,B,i,m); 0<=i && i<=n-m+1;
    @*/
    {
        /*@ unfold hits(A,B,i+1,m); @*/
        /*@ unfold prefix_eq(A,B,i,0); @*/
        ok = 1;
        for (j = 0; j < m0; j++)
        /*@ inv     {str} unchanged;
    take RA = each (integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(str,k)) }; RA==A;
    {substring} unchanged;
    take RB = each (integer k; 0<=k && k<=m) { RW<char>(array_shift<char>(substring,k)) }; RB==B;
        n0==n; m0==m; 0<m && m<=n;
        0<=out && out<=i; out==hits(A,B,i,m); 0<=i && i<=n-m; 0<=j && j<=m;
        (ok==1)==prefix_eq(A,B,i,j);
        hits(A,B,i+1,m)==hits(A,B,i,m)+(prefix_eq(A,B,i,m) ? 1 : 0);
        @*/
        {
            /*@ unfold prefix_eq(A,B,i,j+1); @*/
            /*@ focus RW<char>, i+j; @*/
            /*@ focus RW<char>, j; @*/
            /*@ instantiate i+j; @*/
            /*@ instantiate j; @*/
            if (str[i + j] != substring[j]) {
                ok = 0;
            }
        }
        if (ok == 1) {
            out += 1;
        }
    }
    return out;
}

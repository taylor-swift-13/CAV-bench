int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) rot_idx(integer s,integer k,integer m) {
    s+k<m ? s+k : s+k-m
} @*/
/*@ function [rec] (integer) matched(map<integer,integer> a,map<integer,integer> b,integer m,integer pos,integer s,integer k) {
    k<=0 ? 1 : (a[pos+k-1]==b[rot_idx(s,k-1,m)] ? matched(a,b,m,pos,s,k-1) : 0)
} @*/
/*@ function [rec] (integer) at_shift(map<integer,integer> a,map<integer,integer> b,integer m,integer s,integer k) {
    k<=0 ? 0 : (matched(a,b,m,k-1,s,m)==1 ? 1 : at_shift(a,b,m,s,k-1))
} @*/
/*@ function [rec] (integer) some_shift(map<integer,integer> a,map<integer,integer> b,integer m,integer n,integer k) {
    k<=0 ? 0 : (at_shift(a,b,m,k-1,n-m+1)==1 ? 1 : some_shift(a,b,m,n,k-1))
} @*/
int rotation_match_at(char *a, char *b, int pos, int shift, int n, int m)
/*@ requires 0<=n && n<2147483647; 0<=m && m<1073741823; 0<m && m<=n; 0<=shift && shift<m; 0<=pos && pos+m<=n;
    take A=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; A[n]==0;
    each(integer q; 0<=q && q<n) { 0<A[q] && A[q]<=127 };
    take B=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; B[m]==0;
    each(integer q; 0<=q && q<m) { 0<B[q] && B[q]<=127 };
    ensures return==matched(A,B,m,pos,shift,m);
    take RA=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; RA==A;
    take RB=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; RB==B;
@*/
{
    int ok = 1;
    int j;
    /*@ unfold matched(A,B,m,pos,shift,0); @*/
    for (j = 0; j < m; j++)
    /*@ inv {n} unchanged; {m} unchanged; {pos} unchanged; {shift} unchanged; {a} unchanged; take RA=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; RA==A;
        {b} unchanged; take RB=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; RB==B;
        0<=j && j<=m && ok==matched(A,B,m,pos,shift,j) && 0<=ok && ok<=1; @*/
    {
        /*@ unfold matched(A,B,m,pos,shift,j+1); @*/
        int idx = shift + j;
        if (idx >= m) {
            idx = idx - m;
        }
        /*@ instantiate (pos+j); @*/
        /*@ focus RW<char>, pos+j; @*/
        /*@ instantiate idx; @*/
        /*@ focus RW<char>, idx; @*/
        if (a[pos + j] != b[idx]) {
            ok = 0;
        }
    }
    return ok;
}
int rotation_occurs_at_shift(char *a, char *b, int shift, int n, int m)
/*@ requires 0<=n && n<2147483647; 0<=m && m<1073741823; 0<m && m<=n; 0<=shift && shift<m;
    take A=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; A[n]==0;
    each(integer q; 0<=q && q<n) { 0<A[q] && A[q]<=127 };
    take B=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; B[m]==0;
    each(integer q; 0<=q && q<m) { 0<B[q] && B[q]<=127 };
    ensures return==at_shift(A,B,m,shift,n-m+1);
    take RA=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; RA==A;
    take RB=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; RB==B;
@*/
{
    int found = 0;
    int pos;
    /*@ unfold at_shift(A,B,m,shift,0); @*/
    for (pos = 0; pos <= n - m; pos++)
    /*@ inv {n} unchanged; {m} unchanged; {shift} unchanged; {a} unchanged; take RA=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; RA==A;
        {b} unchanged; take RB=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; RB==B;
        0<=pos && pos<=n-m+1 && found==at_shift(A,B,m,shift,pos) && 0<=found && found<=1; @*/
    {
        /*@ unfold at_shift(A,B,m,shift,pos+1); @*/
        int ok = rotation_match_at(a, b, pos, shift, n, m) ;
        if (ok == 1) {
            found = 1;
        }
    }
    return found;
}
int p154_cycpattern_check(char *a, char *b)
/*@ requires cn_ghost integer n, integer m;
    0<=n && n<2147483647; 0<=m && m<1073741823;
    take A=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; A[n]==0;
    each(integer q; 0<=q && q<n) { 0<A[q] && A[q]<=127 };
    take B=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; B[m]==0;
    each(integer q; 0<=q && q<m) { 0<B[q] && B[q]<=127 };
    ensures (return==1)==(m==0 || (m<=n && some_shift(A,B,m,n,m)==1));
    take RA=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; RA==A;
    take RB=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; RB==B;
@*/
{
    int n0 = strlen(a /*@ n @*/) ;
    int m0 = strlen(b /*@ m @*/) ;
    if (m0 == 0) {
        return 1;
    }
    if (m0 > n0) {
        return 0;
    }
    int found = 0;
    int shift;
    /*@ unfold some_shift(A,B,m,n,0); @*/
    for (shift = 0; shift < m0; shift++)
    /*@ inv {a} unchanged; take RA=each(integer q; 0<=q && q<=n) { RW<char>(array_shift<char>(a,q)) }; RA==A;
        {b} unchanged; take RB=each(integer q; 0<=q && q<=m) { RW<char>(array_shift<char>(b,q)) }; RB==B;
        0<=shift && shift<=m && found==some_shift(A,B,m,n,shift) && 0<=found && found<=1 && n0==n && m0==m && 0<m0 && m0<=n0; @*/
    {
        /*@ unfold some_shift(A,B,m,n,shift+1); @*/
        int ok = rotation_occurs_at_shift(a, b, shift, n0, m0) ;
        if (ok == 1) {
            found = 1;
        }
    }
    return found;
}

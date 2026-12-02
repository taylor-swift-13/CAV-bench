int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (integer) level(map<integer,integer> a,integer k) {
    k<=0 ? 0 : level(a,k-1)+(a[k-1]==40 ? 1 : -1)
} @*/
/*@ function [rec] (integer) prefix_ok(map<integer,integer> a,integer k,integer start) {
    k<=0 ? 1 : ((prefix_ok(a,k-1,start)==1 && start+level(a,k)>=0) ? 1 : 0)
} @*/
int p119_match_parens(char *s1, char *s2)
/*@ requires cn_ghost integer n, integer m;
    0<=n && 0<=m && n+m<2147483647;
    take A = each (integer j; 0<=j && j<=n) { RW<char>(array_shift<char>(s1,j)) }; A[n]==0;
    each (integer j; 0<=j && j<n) { A[j]==40 || A[j]==41 };
    take B = each (integer j; 0<=j && j<=m) { RW<char>(array_shift<char>(s2,j)) }; B[m]==0;
    each (integer j; 0<=j && j<m) { B[j]==40 || B[j]==41 };
    ensures (return==1)==(level(A,n)+level(B,m)==0 && ((prefix_ok(A,n,0)==1 && prefix_ok(B,m,level(A,n))==1) || (prefix_ok(B,m,0)==1 && prefix_ok(A,n,level(B,m))==1)));
    take RA = each (integer j; 0<=j && j<=n) { RW<char>(array_shift<char>(s1,j)) }; each (integer j; 0<=j && j<=n) { RA[j]==A[j] };
    take RB = each (integer j; 0<=j && j<=m) { RW<char>(array_shift<char>(s2,j)) }; each (integer j; 0<=j && j<=m) { RB[j]==B[j] };
@*/
{
    int i;
    int count = 0;
    int can = 1;
    int n1 = strlen(s1 /*@ n @*/) ;
    int n2 = strlen(s2 /*@ m @*/) ;
    /*@ unfold level(A,0); @*/
    /*@ unfold prefix_ok(A,0,0); @*/
    for (i = 0; i < n1; i++)
    /*@ inv {s1} unchanged; take RA = each (integer j; 0<=j && j<=n) { RW<char>(array_shift<char>(s1,j)) }; RA==A;
        {s2} unchanged; take RB = each (integer j; 0<=j && j<=m) { RW<char>(array_shift<char>(s2,j)) }; RB==B;
        n1==n && n2==m && 0<=i && i<=n && count==0+level(A,i) && -(0+i)<=count && count<=0+i && can==((1==1 && prefix_ok(A,i,0)==1) ? 1 : 0); @*/
    {
        /*@ unfold level(A,i+1); @*/
        /*@ unfold prefix_ok(A,i+1,0); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (s1[i] == 40) {
            count += 1;
        } else if (s1[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    /*@ unfold level(B,0); @*/
    /*@ unfold prefix_ok(B,0,level(A,n)); @*/
    for (i = 0; i < n2; i++)
    /*@ inv {s1} unchanged; take RA = each (integer j; 0<=j && j<=n) { RW<char>(array_shift<char>(s1,j)) }; RA==A;
        {s2} unchanged; take RB = each (integer j; 0<=j && j<=m) { RW<char>(array_shift<char>(s2,j)) }; RB==B;
        n1==n && n2==m && 0<=i && i<=m && count==level(A,n)+level(B,i) && -(n+i)<=count && count<=n+i && can==((prefix_ok(A,n,0)==1 && prefix_ok(B,i,level(A,n))==1) ? 1 : 0); @*/
    {
        /*@ unfold level(B,i+1); @*/
        /*@ unfold prefix_ok(B,i+1,level(A,n)); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (s2[i] == 40) {
            count += 1;
        } else if (s2[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    if (count != 0) return 0;
    if (can == 1) return 1;
    count = 0;
    can = 1;
    /*@ unfold level(B,0); @*/
    /*@ unfold prefix_ok(B,0,0); @*/
    for (i = 0; i < n2; i++)
    /*@ inv {s1} unchanged; take RA = each (integer j; 0<=j && j<=n) { RW<char>(array_shift<char>(s1,j)) }; RA==A;
        {s2} unchanged; take RB = each (integer j; 0<=j && j<=m) { RW<char>(array_shift<char>(s2,j)) }; RB==B;
        n1==n && n2==m && 0<=i && i<=m && count==0+level(B,i) && -(0+i)<=count && count<=0+i && can==((1==1 && prefix_ok(B,i,0)==1) ? 1 : 0) && level(A,n)+level(B,m)==0 && !(prefix_ok(A,n,0)==1 && prefix_ok(B,m,level(A,n))==1); @*/
    {
        /*@ unfold level(B,i+1); @*/
        /*@ unfold prefix_ok(B,i+1,0); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (s2[i] == 40) {
            count += 1;
        } else if (s2[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    /*@ unfold level(A,0); @*/
    /*@ unfold prefix_ok(A,0,level(B,m)); @*/
    for (i = 0; i < n1; i++)
    /*@ inv {s1} unchanged; take RA = each (integer j; 0<=j && j<=n) { RW<char>(array_shift<char>(s1,j)) }; RA==A;
        {s2} unchanged; take RB = each (integer j; 0<=j && j<=m) { RW<char>(array_shift<char>(s2,j)) }; RB==B;
        n1==n && n2==m && 0<=i && i<=n && count==level(B,m)+level(A,i) && -(m+i)<=count && count<=m+i && can==((prefix_ok(B,m,0)==1 && prefix_ok(A,i,level(B,m))==1) ? 1 : 0) && level(A,n)+level(B,m)==0 && !(prefix_ok(A,n,0)==1 && prefix_ok(B,m,level(A,n))==1); @*/
    {
        /*@ unfold level(A,i+1); @*/
        /*@ unfold prefix_ok(A,i+1,level(B,m)); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (s1[i] == 40) {
            count += 1;
        } else if (s1[i] == 41) {
            count -= 1;
        }
        if (count < 0) can = 0;
    }
    if (can == 1) return 1;
    return 0;
}

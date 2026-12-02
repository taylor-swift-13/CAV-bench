int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) step(integer s,integer c) { s==0 ? (c==91 ? 1 : 0) : (s==1 ? (c==91 ? 2 : 1) : (s==2 ? (c==93 ? 3 : 2) : (s==3 ? (c==93 ? 4 : 3) : 4))) }
function [rec] (integer) scan(map<integer,integer> a,integer i,integer n,integer s) {
    i>=n ? s : scan(a,i+1,n,step(s,a[i]))
} @*/
int p132_is_nested(char *str)
/*@ requires cn_ghost integer len;
    0<=len && len<2147483647;
    take A = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) };
    A[len]==0;
    each (integer k; 0<=k && k<len) { (A[k]==91 || A[k]==93) };
    ensures (return==1)==(scan(A,0,len,0)==4);
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) }; each (integer k; 0<=k && k<=len) { RA[k]==A[k] };
@*/
{
    int state = 0;
    int i;
    int n = strlen(str /*@ len @*/) ;
    for (i = 0; i < n; i++)
    /*@ inv     {str} unchanged;
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) }; RA==A;
        n==len; 0<=i && i<=n; 0<=state && state<=4; scan(A,0,len,0)==scan(A,i,len,state);
    @*/
    {
        /*@ unfold scan(A,i,len,state); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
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
    /*@ unfold scan(A,i,len,state); @*/
    if (state == 4) {
        return 1;
    }
    return 0;
}

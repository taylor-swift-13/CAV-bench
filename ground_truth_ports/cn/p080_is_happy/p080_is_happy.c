int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (boolean) window_tail(map<integer,integer> a, integer k, integer n) {
    k >= n ? true : a[k] != a[k-1] && a[k] != a[k-2] && window_tail(a,k+1,n)
} @*/
int p080_is_happy(char *s)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    each (integer k; 0<=k && k<=len) { B[k] == A[k] };
    (return == 1) == (len>=3 && A[0]!=A[1] && window_tail(A,2,len));
@*/
{
    int n = strlen(s /*@ len @*/) ;
    int i;
    if (n < 3) {
        return 0;
    }
    /*@ focus RW<char>, 0; @*/
    /*@ focus RW<char>, 1; @*/
    /*@ instantiate 0; @*/
    /*@ instantiate 1; @*/
    if (s[0] == s[1]) {
        return 0;
    }
    
    for (i = 2; i < n; i++)
    /*@ inv {s} unchanged; n == len; 3 <= len; A[0]!=A[1]; 2 <= i && i <= len;
        take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) }; B==A;
        window_tail(A,2,len) == window_tail(A,i,len);
    @*/
    {
        /*@ unfold window_tail(A,i,len); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i-1; @*/
        /*@ instantiate i-1; @*/
        /*@ focus RW<char>, i-2; @*/
        /*@ instantiate i-2; @*/
        if (s[i] == s[i - 1]) {
            return 0;
        }
        if (s[i] == s[i - 2]) {
            return 0;
        }
    }
    /*@ unfold window_tail(A,i,len); @*/
    return 1;
}

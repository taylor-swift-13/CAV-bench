int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) contribution(integer k, integer x) { (x == 97 || x == 101 || x == 105 || x == 111 || x == 117 || x == 65 || x == 69 || x == 73 || x == 79 || x == 85) ? 1 : 0 }
function [rec] (integer) suffix_sum(map<integer,integer> a, integer k, integer n) {
    k >= n ? 0 : contribution(k,a[k]) + suffix_sum(a,k+1,n)
}
@*/
int p064_vowels_count(char *s)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    each (integer k; 0 <= k && k <= len) { B[k] == A[k] };
    return == suffix_sum(A,0,len) + ((len>0 && (A[len-1]==121 || A[len-1]==89)) ? 1 : 0);
@*/
{
    int n = strlen(s /*@ len @*/) ;
    int count = 0;
    int i;
    for (i = 0; i < n; i++)
    /*@ inv {s} unchanged; n == len; 0 <= i && i <= len;
        take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) }; B == A;
        count + suffix_sum(A,i,len) == suffix_sum(A,0,len);
        0 <= count && count <= i;
    @*/
    {
        /*@ unfold suffix_sum(A,i,len); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        if (s[i] == 97 || s[i] == 101 || s[i] == 105 ||
            s[i] == 111 || s[i] == 117 ||
            s[i] == 65 || s[i] == 69 || s[i] == 73 ||
            s[i] == 79 || s[i] == 85) {
            count = count + 1;
        }
    }
    /*@ unfold suffix_sum(A,i,len); @*/
    /*@ split_case n > 0; @*/
    /*@ focus RW<char>, (len > 0 ? len-1 : 0); @*/
    /*@ instantiate len-1; @*/
    if (n > 0 && (s[n - 1] == 121 || s[n - 1] == 89)) {
        count = count + 1;
    }
    return count;
}

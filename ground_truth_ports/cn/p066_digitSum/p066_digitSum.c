int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) contribution(integer k, integer x) { (65 <= x && x <= 90) ? x : 0 }
function [rec] (integer) suffix_sum(map<integer,integer> a, integer k, integer n) {
    k >= n ? 0 : contribution(k,a[k]) + suffix_sum(a,k+1,n)
}
function [rec] (boolean) safe_prefixes(map<integer,integer> a, integer k, integer n, integer total) {
    k >= n ? true : -2147483648 <= total && total <= 2147483647 &&
        -2147483648 <= total+a[k] && total+a[k] <= 2147483647 &&
        safe_prefixes(a,k+1,n,total+contribution(k,a[k]))
}
@*/
int p066_digitSum(char *s)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    safe_prefixes(A,0,len,0);
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    B == A;
    return == suffix_sum(A,0,len);
@*/
{
    int sum = 0;
    int n = strlen(s /*@ len @*/) ;
    int i;
    for (i = 0; i < n; i++)
    /*@ inv {s} unchanged; n == len; 0 <= i && i <= len;
        take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) }; B == A;
        sum + suffix_sum(A,i,len) == suffix_sum(A,0,len);
        safe_prefixes(A,i,len,sum);
    @*/
    {
        /*@ unfold suffix_sum(A,i,len); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        /*@ unfold safe_prefixes(A,i,len,sum); @*/
        if (s[i] >= 65 && s[i] <= 90) {
            sum = sum + s[i];
        }
    }
    /*@ unfold suffix_sum(A,i,len); @*/
    return sum;
}

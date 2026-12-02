int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) contribution(integer k, integer x) { (rem(k,2) == 0 && (x == 65 || x == 69 || x == 73 || x == 79 || x == 85)) ? 1 : 0 }
function [rec] (integer) suffix_sum(map<integer,integer> a, integer k, integer n) {
    k >= n ? 0 : contribution(k,a[k]) + suffix_sum(a,k+1,n)
}
@*/
int p098_count_upper(char *s)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s,k)) };
    B == A;
    return == suffix_sum(A,0,len);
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
        if (i % 2 == 0) {
            if (s[i] == 65 || s[i] == 69 || s[i] == 73 ||
                s[i] == 79 || s[i] == 85) {
                count = count + 1;
            }
        }
    }
    /*@ unfold suffix_sum(A,i,len); @*/
    return count;
}

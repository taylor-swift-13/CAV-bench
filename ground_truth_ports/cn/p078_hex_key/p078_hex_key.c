int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) contribution(integer k, integer x) { (x == 50 || x == 51 || x == 53 || x == 55 || x == 66 || x == 68) ? 1 : 0 }
function [rec] (integer) suffix_sum(map<integer,integer> a, integer k, integer n) {
    k >= n ? 0 : contribution(k,a[k]) + suffix_sum(a,k+1,n)
}
@*/
int p078_hex_key(char *num)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(num,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(num,k)) };
    B == A;
    return == suffix_sum(A,0,len);
@*/
{
    int out = 0;
    int n = strlen(num /*@ len @*/) ;
    int i;
    for (i = 0; i < n; i++)
    /*@ inv {num} unchanged; n == len; 0 <= i && i <= len;
        take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(num,k)) }; B == A;
        out + suffix_sum(A,i,len) == suffix_sum(A,0,len);
        0 <= out && out <= i;
    @*/
    {
        /*@ unfold suffix_sum(A,i,len); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        if (num[i] == 50 || num[i] == 51 || num[i] == 53 ||
            num[i] == 55 || num[i] == 66 || num[i] == 68) {
            out = out + 1;
        }
    }
    /*@ unfold suffix_sum(A,i,len); @*/
    return out;
}

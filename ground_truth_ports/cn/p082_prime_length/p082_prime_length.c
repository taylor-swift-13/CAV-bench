int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (boolean) no_factor_from(integer v, integer d) {
    d*d > v ? true : rem(v,d) != 0 && no_factor_from(v,d+1)
} @*/
int p082_prime_length(char *str)
/*@ requires cn_ghost integer len; 0 <= len && len <= 2147302921;
        take A = each (integer k; 0 <= k && k <= len) {RW<char>(array_shift<char>(str,k))}; A[len] == 0;
        each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) {RW<char>(array_shift<char>(str,k))}; B == A; (return == 1) == (2 <= len && no_factor_from(len,2));
@*/
{
    int i;
    int n = strlen(str /*@ len @*/)  ;
    if (n < 2) return 0;

     
    for (i = 2; i * i <= n; i++)
    /*@ inv {str} unchanged; n == len; take B = each (integer k; 0 <= k && k <= len) {RW<char>(array_shift<char>(str,k))}; B == A; 2 <= n; 2 <= i && i <= 46340;
        no_factor_from(n,2) == no_factor_from(n,i); @*/
    {
        /*@ unfold no_factor_from(n,i); @*/
        if (n % i == 0) return 0;
    }
    /*@ unfold no_factor_from(n,i); @*/
    return 1;
}

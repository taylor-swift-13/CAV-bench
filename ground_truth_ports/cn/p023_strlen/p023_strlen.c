int p023_strlen(char *str)
/*@ requires cn_ghost integer n;
    0 <= n && n < 2147483647;
    take A = each (integer k; 0 <= k && k <= n) { RW<char>(array_shift<char>(str, k)) };
    A[n] == 0;
    each (integer k; 0 <= k && k < n) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= n) { RW<char>(array_shift<char>(str, k)) }; B == A; return == n;
@*/
{
    int i = 0;
    while (1)
    /*@ inv take B = each (integer k; 0 <= k && k <= n) { RW<char>(array_shift<char>(str, k)) };
        B == A; 0 <= i && i <= n; {str} unchanged;
    @*/
    {
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        if (str[i] == 0) {
            break;
        }
        i++;
    }
    return i;
}

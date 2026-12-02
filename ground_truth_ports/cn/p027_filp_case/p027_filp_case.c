char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n > 0;
    ensures !is_null(return);
        take U = each (integer k; 0 <= k && k < n) {W<char>(array_shift<char>(return,k))};
@*/
int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) flip(integer x) {
    97 <= x && x <= 122 ? x-32 : (65 <= x && x <= 90 ? x+32 : x)
} @*/
char *p027_filp_case(char *str)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(str,k)) };
    A[len]==0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(str,k)) };
    each (integer k; 0 <= k && k <= len) { B[k] == A[k] };
    take O = each (integer k; 0 <= k && k < len) { RW<char>(array_shift<char>(return,k)) };
    take End = RW<char>(array_shift<char>(return,len)); End==0;
    each (integer k; 0 <= k && k < len) { O[k]!=0 && O[k]==flip(A[k]) };
@*/
{
    int i;
    int n = strlen(str /*@ len @*/) ;
    char *out = malloc_char_array(n + 1);
    for (i = 0; i < n; i++)
    /*@ inv take B = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(str,k)) }; B == A; {str} unchanged;
        0 <= i && i <= n; n == len;
        take P = each (integer k; 0 <= k && k < i) { RW<char>(array_shift<char>(out,k)) };
        take U = each (integer k; i <= k && k < n+1) { W<char>(array_shift<char>(out,k)) };
        each (integer k; 0 <= k && k < i) { P[k]!=0 && P[k]==flip(A[k]) };
    @*/
    {
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        /*@ focus W<char>, i; @*/
        int w = str[i];
        if (w >= 97 && w <= 122) {
            w = w - 32;
        } else if (w >= 65 && w <= 90) {
            w = w + 32;
        }
        out[i] = w;
    }
    /*@ focus W<char>, n; @*/
    out[n] = 0;
    return out;
}

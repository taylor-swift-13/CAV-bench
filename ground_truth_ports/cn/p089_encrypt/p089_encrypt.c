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
char *p089_encrypt(char *s)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(s,k)) };
    A[len]==0; each (integer k; 0 <= k && k < len) { 97 <= A[k] && A[k] <= 122 };
    ensures take B = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(s,k)) };
    each (integer k; 0 <= k && k <= len) { B[k] == A[k] };
    take O = each (integer k; 0 <= k && k < len) { RW<char>(array_shift<char>(return,k)) };
    take End = RW<char>(array_shift<char>(return,len)); End==0;
    each (integer k; 0 <= k && k < len) { O[k]!=0 && O[k]==rem(A[k]+4-97,26)+97 };
@*/
{
    int i;
    int n = strlen(s /*@ len @*/) ;
    char *out = malloc_char_array(n + 1);
    for (i = 0; i < n; i++)
    /*@ inv take B = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(s,k)) }; B == A; {s} unchanged;
        0 <= i && i <= n; n == len;
        take P = each (integer k; 0 <= k && k < i) { RW<char>(array_shift<char>(out,k)) };
        take U = each (integer k; i <= k && k < n+1) { W<char>(array_shift<char>(out,k)) };
        each (integer k; 0 <= k && k < i) { P[k]!=0 && P[k]==rem(A[k]+4-97,26)+97 };
    @*/
    {
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        /*@ focus W<char>, i; @*/
        int w = (s[i] + 4 - 97) % 26 + 97;
        out[i] = w;
    }
    /*@ focus W<char>, n; @*/
    out[n] = 0;
    return out;
}

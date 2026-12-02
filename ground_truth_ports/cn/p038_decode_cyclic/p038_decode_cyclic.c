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
/*@ function (integer) source_index(integer n, integer k) {
    k < (n/3)*3 ? (rem(k+1,3)==1 ? k+2 : k-1) : k
} @*/
char *p038_decode_cyclic(char *s)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(s,k)) };
    A[len]==0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(s,k)) };
    each (integer k; 0 <= k && k <= len) { B[k] == A[k] };
    take O = each (integer k; 0 <= k && k < len) { RW<char>(array_shift<char>(return,k)) };
    take End = RW<char>(array_shift<char>(return,len)); End==0;
    each (integer k; 0 <= k && k < len) { O[k]!=0 && O[k]==A[source_index(len,k)] };
@*/
{
    int n = strlen(s /*@ len @*/) ;
    char *out = malloc_char_array(n + 1);
    int full = (n / 3) * 3;
    int i;
    for (i = 0; i < n; i++)
    /*@ inv take B = each (integer k; 0 <= k && k < len+1) { RW<char>(array_shift<char>(s,k)) }; B == A; {s} unchanged;
        0 <= i && i <= n; n == len;
        full == (len/3)*3; take P = each (integer k; 0 <= k && k < i) { RW<char>(array_shift<char>(out,k)) };
        take U = each (integer k; i <= k && k < n+1) { W<char>(array_shift<char>(out,k)) };
        each (integer k; 0 <= k && k < i) { P[k]!=0 && P[k]==A[source_index(len,k)] };
    @*/
    {
        /*@ focus W<char>, i; @*/
        if (i < full) {
            if ((i + 1) % 3 == 1) {
                
                /*@ focus RW<char>, i; @*/
                /*@ focus RW<char>, i+2; @*/
                /*@ instantiate i+2; @*/
                out[i] = s[i + 2];
            } else {
                
                /*@ focus RW<char>, i; @*/
                /*@ focus RW<char>, i-1; @*/
                /*@ instantiate i-1; @*/
                out[i] = s[i - 1];
            }
        } else {
            
            /*@ focus RW<char>, i; @*/
            /*@ instantiate i; @*/
            out[i] = s[i];
        }
    }
    /*@ focus W<char>, n; @*/
    out[n] = 0;
    return out;
}

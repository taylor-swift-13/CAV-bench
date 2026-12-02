char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n > 0;
    ensures
        take U = each (integer k; 0 <= k && k < n) {RW<char>(array_shift<char>(return,k))};
@*/
int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
char *p011_string_xor(char *a, char *b)
/*@ requires cn_ghost integer na, integer nb;
    0 <= na && na < 2147483647;
    take A = each (integer k; 0 <= k && k < na+1) { RW<char>(array_shift<char>(a,k)) };
    A[na]==0; each (integer k; 0 <= k && k < na) { A[k] != 0 && -2147483648 <= A[k] && A[k] <= 2147483647 };
    0 <= nb && nb < 2147483647;
    take D = each (integer k; 0 <= k && k < nb+1) { RW<char>(array_shift<char>(b,k)) };
    D[nb]==0; each (integer k; 0 <= k && k < nb) { D[k] != 0 && -2147483648 <= D[k] && D[k] <= 2147483647 };
    ensures take B = each (integer k; 0 <= k && k < na+1) { RW<char>(array_shift<char>(a,k)) };
    each (integer k; 0 <= k && k <= na) { B[k] == A[k] };
    take E = each (integer k; 0 <= k && k < nb+1) { RW<char>(array_shift<char>(b,k)) };
    each (integer k; 0 <= k && k <= nb) { E[k] == D[k] };
    take O = each (integer k; 0 <= k && k < (na <= nb ? na : nb)) { RW<char>(array_shift<char>(return,k)) };
    take End = RW<char>(array_shift<char>(return,(na <= nb ? na : nb))); End==0;
    each (integer k; 0 <= k && k < (na <= nb ? na : nb)) { O[k]!=0 && O[k]==(A[k] == D[k] ? 48 : 49) };
@*/
{
    int i;
    int n1 = strlen(a /*@ na @*/) ;
    int n2 = strlen(b /*@ nb @*/) ;
    int n;
    char *output;

    if (n1 < n2) {
        n = n1;
    } else {
        n = n2;
    }

    
    output = malloc_char_array(n + 1);
    for (i = 0; i < n; i++)
    /*@ inv take B = each (integer k; 0 <= k && k < na+1) { RW<char>(array_shift<char>(a,k)) }; B == A; {a} unchanged;
        take E = each (integer k; 0 <= k && k < nb+1) { RW<char>(array_shift<char>(b,k)) }; E == D; {b} unchanged;
        0 <= i && i <= n; n == (na <= nb ? na : nb);
        take P = each (integer k; 0 <= k && k < i) { RW<char>(array_shift<char>(output,k)) };
        take U = each (integer k; i <= k && k < n+1) { RW<char>(array_shift<char>(output,k)) };
        each (integer k; 0 <= k && k < i) { P[k]!=0 && P[k]==(A[k] == D[k] ? 48 : 49) };
    @*/
    {
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (a[i] == b[i]) {
            output[i] = 48;
        } else {
            output[i] = 49;
        }
    }
    /*@ focus RW<char>, n; @*/
    output[n] = 0;
    return output;
}

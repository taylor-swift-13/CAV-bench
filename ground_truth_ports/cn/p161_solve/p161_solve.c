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
/*@ function [rec] (boolean) letter_in(map<integer,integer> a,integer k) {
    k<=0 ? false : (65<=a[k-1] && a[k-1]<=90) || (97<=a[k-1] && a[k-1]<=122) || letter_in(a,k-1)
} @*/
char *p161_solve(char *s)
/*@ requires cn_ghost integer len; 0<=len && len<2147483647;
    take A = each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) };
    A[len]==0; each (integer k; 0<=k && k<len) { 0<A[k] && A[k]<=127 };
    ensures take B = each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) }; each (integer k; 0<=k && k<=len) { B[k]==A[k] };
    take O = each (integer j; 0<=j && j<len) { RW<char>(array_shift<char>(return,j)) };
    take End = RW<char>(array_shift<char>(return,len)); End==0;
    each (integer k; 0<=k && k<len) { O[k]!=0 && O[k]==(letter_in(A,len) ? flip(A[k]) : A[len-1-k]) };
@*/
{
    int i;
    int n = strlen(s /*@ len @*/) ;
    int has_letter = 0;
    char *out = malloc_char_array(n + 1);
    /*@ unfold letter_in(A,0); @*/
    for (i = 0; i < n; i++)
    /*@ inv {s} unchanged; n==len; 0<=i && i<=len;
        take B = each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) }; B==A;
        take U = each (integer j; 0<=j && j<n+1) { W<char>(array_shift<char>(out,j)) };
        (has_letter==1)==letter_in(A,i);
    @*/
    {
        /*@ unfold letter_in(A,i+1); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        int w = s[i];
        if ((w >= 65 && w <= 90) || (w >= 97 && w <= 122)) {
            has_letter = 1;
        }
    }
    if (has_letter == 1) {
        for (i = 0; i < n; i++)
    /*@ inv {s} unchanged; n==len; 0<=i && i<=len;
        take B = each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) }; B==A;
        letter_in(A,len);
        take P = each (integer j; 0<=j && j<i) { RW<char>(array_shift<char>(out,j)) };
        take U = each (integer j; i<=j && j<n+1) { W<char>(array_shift<char>(out,j)) };
        each (integer k; 0<=k && k<i) { P[k]!=0 && P[k]==flip(A[k]) };
    @*/
    {
        /*@ focus W<char>, i; @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
            int w = s[i];
            if (w >= 65 && w <= 90) {
                w = w + 32;
            } else if (w >= 97 && w <= 122) {
                w = w - 32;
            }
            out[i] = w;
        }
    } else {
        for (i = 0; i < n; i++)
    /*@ inv {s} unchanged; n==len; 0<=i && i<=len;
        take B = each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) }; B==A;
        !letter_in(A,len);
        take P = each (integer j; 0<=j && j<i) { RW<char>(array_shift<char>(out,j)) };
        take U = each (integer j; i<=j && j<n+1) { W<char>(array_shift<char>(out,j)) };
        each (integer k; 0<=k && k<i) { P[k]!=0 && P[k]==A[len-1-k] };
    @*/
    {
        /*@ focus W<char>, i; @*/
        /*@ split_case i==n-1-i; @*/
        /*@ focus RW<char>, i; @*/
        /*@ focus RW<char>, n-1-i; @*/
        /*@ instantiate n-1-i; @*/
            out[i] = s[n - 1 - i];
            /*@ focus RW<char>, i; @*/
        }
    }
    /*@ focus W<char>, n; @*/
    out[n] = 0;
    return out;
}

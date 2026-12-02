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
/*@ function (boolean) vowel(integer c) {
    c==65 || c==69 || c==73 || c==79 || c==85 || c==97 || c==101 || c==105 || c==111 || c==117
}
function [rec] (integer) kept(map<integer,integer> a,integer k) {
    k<=0 ? 0 : kept(a,k-1)+(vowel(a[k-1]) ? 0 : 1)
} @*/
char *p051_remove_vowels(char *text)
/*@ requires cn_ghost integer len; 0<=len && len<2147483647;
    take A = each (integer idx; 0<=idx && idx<len+1) { RW<char>(array_shift<char>(text,idx)) };
    A[len]==0; each (integer k; 0<=k && k<len) { 0<A[k] && A[k]<=127 };
    ensures let size=kept(A,len); 0<=size && size<=len;
    take B = each (integer idx; 0<=idx && idx<len+1) { RW<char>(array_shift<char>(text,idx)) }; each (integer k; 0<=k && k<=len) {B[k]==A[k]};
    take O = each (integer idx; 0<=idx && idx<size) { RW<char>(array_shift<char>(return,idx)) };
    each (integer k; 0<=k && k<size) {O[k]!=0};
    each (integer x; 0<=x && x<len && !vowel(A[x])) { 0<=kept(A,x) && kept(A,x)<size && O[kept(A,x)]==A[x] };
    take End=RW<char>(array_shift<char>(return,size)); End==0;
    take Spare = each (integer idx; size+1<=idx && idx<len+1) { W<char>(array_shift<char>(return,idx)) };
@*/
{
    int i;
    int j = 0;
    int n = strlen(text /*@ len @*/) ;
    char *out = malloc_char_array(n + 1);
    /*@ unfold kept(A,0); @*/
    for (i = 0; i < n; i++)
    /*@ inv {text} unchanged; n==len; 0<=j && j<=i && i<=len; j==kept(A,i);
        take B = each (integer idx; 0<=idx && idx<len+1) { RW<char>(array_shift<char>(text,idx)) }; B==A;
        take P = each (integer idx; 0<=idx && idx<j) { RW<char>(array_shift<char>(out,idx)) };
        take U = each (integer idx; j<=idx && idx<n+1) { W<char>(array_shift<char>(out,idx)) };
        each (integer k; 0<=k && k<j) {P[k]!=0};
        each (integer x; 0<=x && x<i && !vowel(A[x])) { 0<=kept(A,x) && kept(A,x)<j && P[kept(A,x)]==A[x] };
    @*/
    {
        /*@ unfold kept(A,i+1); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        int c = text[i];
        if (c == 65 || c == 69 || c == 73 || c == 79 || c == 85 ||
            c == 97 || c == 101 || c == 105 || c == 111 || c == 117) {
        } else {
            /*@ focus W<char>, j; @*/
            out[j] = c;
            /*@ focus RW<char>, j; @*/
            j = j + 1;
        }
    }
    /*@ focus W<char>, j; @*/
    out[j] = 0;
    return out;
}

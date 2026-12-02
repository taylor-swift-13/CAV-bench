int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (boolean) mirrored(map<integer,integer> a, integer left, integer right) {
    left >= right ? true : a[left] == a[right] && mirrored(a,left+1,right-1)
} @*/
int p048_is_palindrome(char *text)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(text,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(text,k)) };
    each (integer k; 0 <= k && k <= len) { B[k] == A[k] };
    (return == 1) == mirrored(A,0,len-1);
@*/
{
    int i = 0;
    int j = strlen(text /*@ len @*/) ;

    if (j == 0) {
        /*@ unfold mirrored(A,0,len-1); @*/
        return 1;
    }

    j = j - 1;
    
    while (i < j)
    /*@ inv {text} unchanged; 0 <= i && i <= len; j == len-1-i;
        take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(text,k)) }; B == A; mirrored(A,0,len-1) == mirrored(A,i,j);
    @*/
    {
        /*@ unfold mirrored(A,i,j); @*/
        /*@ focus RW<char>, i; @*/
        /*@ focus RW<char>, j; @*/
        /*@ instantiate i; @*/
        /*@ instantiate j; @*/
        if (text[i] != text[j]) {
            return 0;
        }
        i = i + 1;
        j = j - 1;
    }
    /*@ unfold mirrored(A,i,j); @*/
    return 1;
}

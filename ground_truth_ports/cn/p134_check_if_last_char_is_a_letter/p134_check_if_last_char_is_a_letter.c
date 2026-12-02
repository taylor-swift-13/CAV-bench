int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
int p134_check_if_last_char_is_a_letter(char *txt)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(txt,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { 0 < A[k] && A[k] <= 127 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(txt,k)) };
    B == A;
    (return == 1) == (1 <= len && ((65 <= A[len-1] && A[len-1] <= 90) ||
        (97 <= A[len-1] && A[len-1] <= 122)) && (len == 1 || A[len-2] == 32));
@*/
{
    int n = strlen(txt /*@ len @*/) ;
    if (n == 0) return 0;

    /*@ focus RW<char>, n-1; @*/
    /*@ instantiate len-1; @*/
    int chr = txt[n - 1];
    if (chr < 65) return 0;
    if (chr > 90 && chr < 97) return 0;
    if (chr > 122) return 0;

    if (n == 1) return 1;

    
    /*@ focus RW<char>, n-2; @*/
    /*@ instantiate len-2; @*/
    chr = txt[n - 2];
    if (chr == 32) return 1;
    return 0;
}

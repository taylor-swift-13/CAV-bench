int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (boolean) balanced_from(map<integer,integer> a, integer k, integer n, integer level) {
    level < 0 ? false : (k >= n ? level == 0 :
        balanced_from(a,k+1,n,level + (a[k] == 40 ? 1 : (a[k] == 41 ? -1 : 0))))
} @*/
int p061_correct_bracketing(char *brackets)
/*@ requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(brackets,k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] == 40 || A[k] == 41 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(brackets,k)) };
    each (integer k; 0 <= k && k <= len) { B[k] == A[k] };
    (return == 1) == balanced_from(A,0,len,0);
@*/
{
    int level = 0;
    int n = strlen(brackets /*@ len @*/) ;
    int i;
    
    for (i = 0; i < n; i++)
    /*@ inv {brackets} unchanged; n == len; 0 <= i && i <= len; 0 <= level && level <= i;
        take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(brackets,k)) }; B == A;
        balanced_from(A,0,len,0) == balanced_from(A,i,len,level);
    @*/
    {
        /*@ unfold balanced_from(A,i,len,level); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        if (brackets[i] == 40) {
            level = level + 1;
        } else if (brackets[i] == 41) {
            level = level - 1;
        }
        if (level < 0) {
            /*@ unfold balanced_from(A,i+1,len,level); @*/
            return 0;
        }
    }
    /*@ unfold balanced_from(A,i,len,level); @*/
    if (level != 0) {
        return 0;
    }
    return 1;
}

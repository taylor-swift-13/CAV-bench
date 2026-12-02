int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) fold_case(integer c) {
    65<=c && c<=90 ? c+32 : c
} @*/
/*@ function [rec] (integer) was_seen(map<integer,integer> a,integer k,integer c) {
    k<=0 ? 0 : (fold_case(a[k-1])==c ? 1 : was_seen(a,k-1,c))
} @*/
/*@ function [rec] (integer) unique_count(map<integer,integer> a,integer k) {
    k<=0 ? 0 : unique_count(a,k-1)+(was_seen(a,k-1,fold_case(a[k-1]))==0 ? 1 : 0)
} @*/
int p016_count_distinct_characters(char *str)
/*@ requires cn_ghost integer len;
    0<=len && len<2147483647;
    take A = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) };
    A[len]==0;
    each (integer k; 0<=k && k<len) { 0<A[k] && A[k]<=127 };
    ensures return==unique_count(A,len);
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) }; each (integer k; 0<=k && k<=len) { RA[k]==A[k] };
@*/
{
    int n = strlen(str /*@ len @*/) ;
    int count = 0;
    int i;
    /*@ unfold unique_count(A,0); @*/
    for (i = 0; i < n; i++)
    /*@ inv     {str} unchanged;
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) }; RA==A;
        n==len; 0<=i && i<=n && 0<=count && count<=i && count==unique_count(A,i);
    @*/ {
        /*@ unfold unique_count(A,i+1); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        int c = str[i];
        int seen = 0;
        int j;
        if (c >= 65 && c <= 90) {
            c = c + 32;
        }
        /*@ unfold was_seen(A,0,c); @*/
        for (j = 0; j < i; j++)
    /*@ inv     {str} unchanged;
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(str,k)) }; RA==A;
        n==len; 0<=i && i<=n && 0<=count && count<=i && count==unique_count(A,i) && i<n && 0<=j && j<=i && c==fold_case(A[i]) && seen==was_seen(A,j,c) && unique_count(A,i+1)==count+(was_seen(A,i,fold_case(A[i]))==0 ? 1 : 0);
    @*/ {
            /*@ unfold was_seen(A,j+1,c); @*/
            /*@ focus RW<char>, j; @*/
        /*@ instantiate j; @*/
            int d = str[j];
            if (d >= 65 && d <= 90) {
                d = d + 32;
            }
            if (d == c) {
                seen = 1;
            }
        }
        if (seen == 0) {
            count = count + 1;
        }
    }
    return count;
}

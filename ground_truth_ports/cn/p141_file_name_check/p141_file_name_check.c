int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) initial_ok(integer c) {
    ((65<=c && c<=90) || (97<=c && c<=122)) ? 1 : 0
} @*/
/*@ function (integer) suffix_ok(map<integer,integer> a,integer n) {
    (a[n-4]==46 && ((a[n-3]==116 && a[n-2]==120 && a[n-1]==116) || (a[n-3]==101 && a[n-2]==120 && a[n-1]==101) || (a[n-3]==100 && a[n-2]==108 && a[n-1]==108))) ? 1 : 0
} @*/
/*@ function [rec] (integer) digits(map<integer,integer> a,integer k) {
    k<=0 ? 0 : digits(a,k-1)+((48<=a[k-1] && a[k-1]<=57) ? 1 : 0)
} @*/
/*@ function [rec] (integer) dots(map<integer,integer> a,integer k) {
    k<=0 ? 0 : dots(a,k-1)+((a[k-1]==46) ? 1 : 0)
} @*/
int p141_file_name_check(char *file_name)
/*@ requires cn_ghost integer len;
    0<=len && len<2147483647;
    take A = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(file_name,k)) };
    A[len]==0;
    each (integer k; 0<=k && k<len) { 0<A[k] && A[k]<=127 };
    ensures return==((5<=len && initial_ok(A[0])==1 && suffix_ok(A,len)==1 && digits(A,len)<=3 && dots(A,len)==1) ? 1 : 0);
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(file_name,k)) }; each (integer k; 0<=k && k<=len) { RA[k]==A[k] };
@*/
{
    int numdigit = 0;
    int numdot = 0;
    int i = 0;
    int alpha = 0;
    int suffix = 0;
    int n = strlen(file_name /*@ len @*/) ;
    if (n < 5) {
        return 0;
    }
    /*@ focus RW<char>, 0; @*/
        /*@ instantiate 0; @*/
    int w = file_name[0];
    if (w >= 65) {
        if (w <= 90) {
            alpha = 1;
        } else {
            if (w >= 97) {
                if (w <= 122) {
                    alpha = 1;
                }
            }
        }
    }
    if (alpha == 0) {
        return 0;
    }
    /*@ focus RW<char>, n-4; @*/
        /*@ instantiate n-4; @*/
    int c0 = file_name[n - 4];
    /*@ focus RW<char>, n-3; @*/
        /*@ instantiate n-3; @*/
    int c1 = file_name[n - 3];
    /*@ focus RW<char>, n-2; @*/
        /*@ instantiate n-2; @*/
    int c2 = file_name[n - 2];
    /*@ focus RW<char>, n-1; @*/
        /*@ instantiate n-1; @*/
    int c3 = file_name[n - 1];
    if (c0 == 46) {
        if (c1 == 116) {
            if (c2 == 120) {
                if (c3 == 116) {
                    suffix = 1;
                }
            }
        }
        if (c1 == 101) {
            if (c2 == 120) {
                if (c3 == 101) {
                    suffix = 1;
                }
            }
        }
        if (c1 == 100) {
            if (c2 == 108) {
                if (c3 == 108) {
                    suffix = 1;
                }
            }
        }
    }
    if (suffix == 0) {
        return 0;
    }
    /*@ unfold digits(A,0); @*/
    /*@ unfold dots(A,0); @*/
    while (i < n)
    /*@ inv     {file_name} unchanged;
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(file_name,k)) }; RA==A;
        n==len; 5<=len && initial_ok(A[0])==1 && suffix_ok(A,len)==1 && 0<=i && i<=n && 0<=numdigit && numdigit<=i && 0<=numdot && numdot<=i && numdigit==digits(A,i) && numdot==dots(A,i);
    @*/ {
        /*@ unfold digits(A,i+1); @*/
        /*@ unfold dots(A,i+1); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        if (file_name[i] >= 48 && file_name[i] <= 57) {
            numdigit += 1;
        }
        if (file_name[i] == 46) {
            numdot += 1;
        }
        i += 1;
    }
    if (numdigit > 3) {
        return 0;
    }
    if (numdot != 1) {
        return 0;
    }
    return 1;
}

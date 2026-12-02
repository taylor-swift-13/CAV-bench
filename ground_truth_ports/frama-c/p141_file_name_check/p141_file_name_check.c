#include <__fc_string_axiomatic.h>
/*@ requires 0 <= strlen(str) < 2147483647;
    requires \valid(str+(0..strlen(str)));
    requires \initialized(str+(0..strlen(str)));
    requires str[strlen(str)] == 0;
    requires \forall integer j; 0 <= j < strlen(str) ==> str[j] != 0;
    assigns \nothing;
    ensures \result == strlen(str);
*/
int strlen(char *str);
/*@ logic integer initial_ok(integer c) =
    ((65<=c && c<=90) || (97<=c && c<=122)) ? 1 : 0; */
/*@ logic integer suffix_ok{L}(char* a,integer n) =
    (a[n-4]==46 && ((a[n-3]==116 && a[n-2]==120 && a[n-1]==116) || (a[n-3]==101 && a[n-2]==120 && a[n-1]==101) || (a[n-3]==100 && a[n-2]==108 && a[n-1]==108))) ? 1 : 0; */
/*@ logic integer digits{L}(char* a,integer k) =
    k<=0 ? 0 : digits(a,k-1)+((48<=a[k-1] && a[k-1]<=57) ? 1 : 0); */
/*@ logic integer dots{L}(char* a,integer k) =
    k<=0 ? 0 : dots(a,k-1)+((a[k-1]==46) ? 1 : 0); */
/*@ requires 0<=strlen(file_name)<2147483647;
    requires \valid(file_name+(0..strlen(file_name))) && \initialized(file_name+(0..strlen(file_name)));
    requires file_name[strlen(file_name)]==0;
    requires \forall integer k; 0<=k<strlen(file_name) ==> 0<file_name[k] && file_name[k]<=127;
    assigns \nothing;
    ensures \result==((5<=strlen(file_name) && initial_ok(file_name[0])==1 && suffix_ok(file_name,strlen(file_name))==1 && digits(file_name,strlen(file_name))<=3 && dots(file_name,strlen(file_name))==1) ? 1 : 0);
*/
int p141_file_name_check(char *file_name)
{
    int numdigit = 0;
    int numdot = 0;
    int i = 0;
    int alpha = 0;
    int suffix = 0;
    int n = strlen(file_name) ;
    if (n < 5) {
        return 0;
    }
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
    int c0 = file_name[n - 4];
    int c1 = file_name[n - 3];
    int c2 = file_name[n - 2];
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
    /*@ loop invariant n==strlen(file_name) && 5<=strlen(file_name) && initial_ok(file_name[0])==1 && suffix_ok(file_name,strlen(file_name))==1 && 0<=i && i<=n && 0<=numdigit && numdigit<=i && 0<=numdot && numdot<=i && numdigit==digits(file_name,i) && numdot==dots(file_name,i);
        loop assigns i,numdigit,numdot; loop variant n-i; */
    while (i < n) {
        /*@ assert digits(file_name,i+1)==numdigit+(48<=file_name[i]<=57 ? 1 : 0); */
        /*@ assert dots(file_name,i+1)==numdot+(file_name[i]==46 ? 1 : 0); */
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

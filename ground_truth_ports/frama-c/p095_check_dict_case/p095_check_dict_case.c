#include <__fc_string_axiomatic.h>
/*@ predicate lower_char(integer c) = 97<=c<=122;
    predicate upper_char(integer c) = 65<=c<=90;
    predicate scanned{L}(char **keys,integer n,integer k,integer i,integer r,integer j) =
      0<=r<n && 0<=j<strlen(keys[r]) && (r<k || (r==k && j<i));
    predicate lower_prefix{L}(char **keys,integer n,integer k,integer i) =
      \forall integer r,j; scanned(keys,n,k,i,r,j) ==> lower_char(keys[r][j]);
    predicate upper_prefix{L}(char **keys,integer n,integer k,integer i) =
      \forall integer r,j; scanned(keys,n,k,i,r,j) ==> upper_char(keys[r][j]);
*/
/*@ requires 0<=dict_size<=100;
    requires \valid(keys+(0..dict_size-1)) && \initialized(keys+(0..dict_size-1));
    requires \forall integer r; 0<=r<dict_size ==> 0<=strlen(keys[r])<=100;
    requires \forall integer r; 0<=r<dict_size ==> \valid((char*)keys[r]+(0..strlen(keys[r])));
    requires \forall integer r; 0<=r<dict_size ==> \initialized(keys[r]+(0..strlen(keys[r])));
    requires \forall integer r; 0<=r<dict_size ==> keys[r][strlen(keys[r])]==0;
    requires \forall integer r,j; 0<=r<dict_size && 0<=j<strlen(keys[r]) ==> 0<keys[r][j]<=127;
    requires \forall integer r; 0<=r<dict_size ==>
      \separated(keys+(0..dict_size-1),keys[r]+(0..strlen(keys[r])));
    requires \forall integer r,s; 0<=r<s<dict_size ==>
      \separated(keys[r]+(0..strlen(keys[r])),keys[s]+(0..strlen(keys[s])));
    assigns \nothing;
    ensures \result==0 || \result==1;
    ensures (\result==1) <==> (dict_size>0 &&
      (lower_prefix(keys,dict_size,dict_size,0) || upper_prefix(keys,dict_size,dict_size,0)));
*/
int check_dict_case(const char** keys, int dict_size)
{
    int islower = 0, isupper = 0;
    if (dict_size == 0) {
        return 0;
    }
    /*@ loop invariant 0<=k<=dict_size;
        loop invariant (islower==0 || islower==1) && (isupper==0 || isupper==1) && islower+isupper<=1;
        loop invariant (isupper==0) <==> lower_prefix(keys,dict_size,k,0);
        loop invariant (islower==0) <==> upper_prefix(keys,dict_size,k,0);
        loop assigns k,islower,isupper; loop variant dict_size-k; */
    for (int k = 0; k < dict_size; k++) {
        const char* key = keys[k];
        /*@ loop invariant 0<=i<=strlen(key) && key==keys[k];
        loop invariant (islower==0 || islower==1) && (isupper==0 || isupper==1) && islower+isupper<=1;
        loop invariant (isupper==0) <==> lower_prefix(keys,dict_size,k,i);
        loop invariant (islower==0) <==> upper_prefix(keys,dict_size,k,i);
        loop assigns i,islower,isupper; loop variant strlen(key)-i; */
        for (int i = 0; key[i] != '\0'; i++) {
            /*@ assert i<strlen(keys[k]);
             */
            /*@ assert lower_prefix(keys,dict_size,k,i+1) <==>
                       (lower_prefix(keys,dict_size,k,i) && lower_char(key[i])); */
            /*@ assert upper_prefix(keys,dict_size,k,i+1) <==>
                       (upper_prefix(keys,dict_size,k,i) && upper_char(key[i])); */
            if (key[i] < 65 || (key[i] > 90 && key[i] < 97) || key[i] > 122) {
                return 0;
            }
            if (key[i] >= 65 && key[i] <= 90) isupper = 1;
            if (key[i] >= 97 && key[i] <= 122) islower = 1;
            if (isupper + islower == 2) {
                return 0;
            }
        }
    }
    return 1;
}

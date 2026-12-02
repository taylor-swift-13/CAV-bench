#include "string.h"
/*@ requires 0<=strings_size<=100;
    requires \valid(strings+(0..strings_size-1)) && \initialized(strings+(0..strings_size-1));
    requires \forall integer r; 0<=r<strings_size ==> valid_read_string(strings[r]);
    requires \forall integer r; 0<=r<strings_size ==> 0<=strlen(strings[r])<2147483647;
    requires \forall integer r; 0<=r<strings_size ==> \valid((char*)strings[r]+(0..strlen(strings[r])));
    requires \forall integer r; 0<=r<strings_size ==> \initialized(strings[r]+(0..strlen(strings[r])));
    requires \forall integer r; 0<=r<strings_size ==> strings[r][strlen(strings[r])]==0;
    requires \forall integer r,k; 0<=r<strings_size && 0<=k<strlen(strings[r]) ==> 0<strings[r][k]<=127;
    requires \forall integer r; 0<=r<strings_size ==>
      \separated(strings+(0..strings_size-1),strings[r]+(0..strlen(strings[r])));
    requires \forall integer r,t; 0<=r<t<strings_size ==>
      \separated(strings[r]+(0..strlen(strings[r])),strings[t]+(0..strlen(strings[t])));
    assigns \nothing;
    ensures strings_size==0 ==> \result==\null;
    ensures strings_size>0 ==> (\exists integer r; 0<=r<strings_size && \result==strings[r] &&
      (\forall integer j; 0<=j<strings_size ==> strlen(strings[j])<=strlen(strings[r])) &&
      (\forall integer j; 0<=j<r ==> strlen(strings[j])<strlen(strings[r])));
*/
const char* longest(const char** strings, int strings_size)
{
    if (strings_size == 0) {
        return 0;
    }
    int best = -1;
    int best_idx = -1;
    int len = 0;
    const char* cur = 0;
    /*@ loop invariant 0<=i<=strings_size;
        loop invariant (i==0 && best==-1 && best_idx==-1) ||
          (0<i && 0<=best_idx<i && best==strlen(strings[best_idx]) && 0<=best<2147483647);
        loop invariant \forall integer j; 0<=j<i ==> strlen(strings[j])<=best;
        loop invariant \forall integer j; 0<=j<best_idx ==> strlen(strings[j])<best;
        loop assigns i,cur,len,best,best_idx; loop variant strings_size-i; */
    for (int i=0;i<strings_size;i++)
    {
        cur = strings[i];
        len = (int)strlen(cur) ;
        if (len > best) {
            best = len;
            best_idx = i;
        }
    }
    return strings[best_idx];
}

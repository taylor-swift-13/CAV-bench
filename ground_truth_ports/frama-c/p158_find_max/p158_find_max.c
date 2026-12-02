#include "string.h"
/*@ logic integer byte_cmp{L}(char *a,char *b,integer k) =
      a[k]==0 || a[k]!=b[k] ? a[k]-b[k] : byte_cmp(a,b,k+1); */
/*@ requires valid_read_string(s1) && valid_read_string(s2);
    requires \separated(s1+(0..strlen(s1)),s2+(0..strlen(s2)));
    requires \valid((char*)s1+(0..strlen(s1))) && \valid((char*)s2+(0..strlen(s2)));
    requires \initialized(s1+(0..strlen(s1))) && \initialized(s2+(0..strlen(s2)));
    requires 0<=strlen(s1)<2147483647 && 0<=strlen(s2)<2147483647;
    requires \forall integer k; 0<=k<strlen(s1) ==> 0<s1[k]<=127;
    requires \forall integer k; 0<=k<strlen(s2) ==> 0<s2[k]<=127;
    assigns \nothing;
    ensures \result==byte_cmp(s1,s2,0);
*/
extern int strcmp(const char *s1,const char *s2);
/*@ logic integer encountered{L}(char *s,integer k,integer ch) =
        k<=0 ? 0 : (s[k-1]==ch ? 1 : encountered(s,k-1,ch));
    logic integer distinct_count{L}(char *s,integer k) =
        k<=0 ? 0 : distinct_count(s,k-1)+(encountered(s,k-1,s[k-1])==1 ? 0 : 1);
    logic integer score{L}(char *s) = distinct_count(s,strlen(s));
    logic integer improves{L}(char *s,char *old) =
        (score(s)>score(old) || (score(s)==score(old) && byte_cmp(s,old,0)<0)) ? 1 : 0;
    logic integer best_prefix{L}(char **w,integer k) =
        k<=1 ? 0 : (improves(w[k-1],w[best_prefix(w,k-1)])==1 ? k-1 : best_prefix(w,k-1));
*/
/*@ requires 0<words_size<=100;
    requires \valid(words+(0..words_size-1)) && \initialized(words+(0..words_size-1));
    requires \forall integer r; 0<=r<words_size ==> valid_read_string(words[r]);
    requires \forall integer r; 0<=r<words_size ==> 0<=strlen(words[r])<2147483647;
    requires \forall integer r; 0<=r<words_size ==> \valid(words[r]+(0..strlen(words[r])));
    requires \forall integer r; 0<=r<words_size ==> \initialized(words[r]+(0..strlen(words[r])));
    requires \forall integer r; 0<=r<words_size ==> words[r][strlen(words[r])]==0;
    requires \forall integer r,j; 0<=r<words_size && 0<=j<strlen(words[r]) ==> 0<words[r][j]<=127;
    requires \forall integer r,j; 0<=r<words_size && 0<=j<=strlen(words[r]) ==> 0<=distinct_count(words[r],j)<=128;
    requires \forall integer r; 0<=r<words_size ==>
       \separated(words+(0..words_size-1),words[r]+(0..strlen(words[r])));
    requires \forall integer r,s; 0<=r<s<words_size ==>
       \separated(words[r]+(0..strlen(words[r])),words[s]+(0..strlen(words[s])));
    assigns \nothing;
    ensures \exists integer k; 0<=k<words_size && \result==words[k] &&
       (k==best_prefix(words,words_size) || byte_cmp(words[k],words[best_prefix(words,words_size)],0)==0);
*/
char* find_max(char** words, int words_size)
{
    char* max;
    char* cur;
    int seen[128];
    int maxu;
    int unique;
    int cmp;
    int best_idx;
    int i;
    int j;
    int k;
    int len;
    int ch;
    max = words[0];
    maxu = 0;
    unique = 0;
    cmp = 0;
    best_idx = 0;
    cur = 0;
    i = 0;
    j = 0;
    len = 0;
    ch = 0;
    k = 0;
    /*@ loop invariant 0<=k<=128;
        loop invariant \forall integer h; 0<=h<k ==> seen[h]==0;
        loop assigns k,seen[0..127]; loop variant 128-k; */
    while (k < 128) {
        seen[k] = 0;
        k = k + 1;
    }
    i = 0;
    /*@ loop invariant 0<=i<=words_size;
        loop invariant 0<=best_idx<words_size && best_idx==best_prefix(words,i);
        loop invariant (i==0 && maxu==0 && best_idx==0) ||
          (0<i && best_idx<i && maxu==score(words[best_idx]));
        loop assigns i,j,k,len,ch,cur,unique,max,maxu,cmp,best_idx,seen[0..127];
        loop variant words_size-i; */
    while (i < words_size) {
        k = 0;
        /*@ loop invariant 0<=k<=128;
        loop invariant \forall integer h; 0<=h<k ==> seen[h]==0;
        loop assigns k,seen[0..127]; loop variant 128-k; */
    while (k < 128) {
            seen[k] = 0;
            k = k + 1;
        }
        cur = words[i];
        len = (int)strlen(cur) ;
        unique = 0;
        j = 0;
        ch = 0;
        /*@ loop invariant 0<=j<=len && len==strlen(cur) && cur==words[i];
        loop invariant unique==distinct_count(cur,j) && 0<=unique<=128;
        loop invariant \forall integer h; 0<=h<128 ==> (seen[h]==(encountered(cur,j,h)==1 ? 1 : 0));
        loop assigns j,ch,unique,seen[0..127]; loop variant len-j; */
        while (j < len) {
            /*@ assert \forall integer h; 0<=h<128 ==> encountered(cur,j+1,h)==(cur[j]==h ? 1 : encountered(cur,j,h)); */
            /*@ assert distinct_count(cur,j+1)==unique+(encountered(cur,j,cur[j])==1 ? 0 : 1); */
            ch = cur[j];
            if (seen[ch] == 0) {
                seen[ch] = 1;
                unique = unique + 1;
            }
            j = j + 1;
        }
        /*@ assert i==0 ==> best_prefix(words,i+1)==0; */
        /*@ assert i>0 ==> best_prefix(words,i+1)==(improves(cur,words[best_idx])==1 ? i : best_idx); */
        if (unique > maxu) {
            max = cur;
            maxu = unique;
            best_idx = i;
        } else {
            if (unique == maxu && i != best_idx) {
                max = words[best_idx];
                cmp = strcmp(cur, max)
                  ;
                if (cmp < 0) {
                    max = cur;
                    best_idx = i;
                }
            }
        }
        i = i + 1;
    }
    max = words[best_idx];
    return max;
}

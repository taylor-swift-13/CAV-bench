#include "string.h"
/*@ predicate (pointer) TextRow(pointer cell,integer size,map<integer,integer> bytes,pointer ptr) {
    take P=RW<char *>(cell); assert(P==ptr);
    take B=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(P,k)) };
    assert(B[size]==0); assert(each(integer k; 0<=k && k<size) { 0<B[k] && B[k]<=127 });
    assert(each(integer k; 0<=k && k<=size) { B[k]==bytes[k] });
    assert(each(integer k; 0<=k && k<size) { 0<bytes[k] && bytes[k]<=127 });
    return P;
} @*/
/*@ function [rec] (boolean) equal_slice(map<integer,integer> a, map<integer,integer> b, integer start,integer n) {
    n<=0 ? true : a[start+n-1]==b[n-1] && equal_slice(a,b,start,n-1)
}
function [rec] (integer) first_hit(map<integer,integer> a, map<integer,integer> b, integer n, integer m, integer i) {
    i+m>n ? -1 : (equal_slice(a,b,i,m) ? i : first_hit(a,b,n,m,i+1))
}
function (boolean) matches(map<integer,map<integer,integer> > rows,map<integer,integer> lens,map<integer,integer> pat,integer plen,integer i) {
    first_hit(rows[i],pat,lens[i],plen,0)>=0
}
function [rec] (integer) retained(map<integer,map<integer,integer> > rows,map<integer,integer> lens,map<integer,integer> pat,integer plen,integer i) {
    i<=0 ? 0 : retained(rows,lens,pat,plen,i-1)+(matches(rows,lens,pat,plen,i-1) ? 1 : 0)
}
@*/
/*@ spec strstr(pointer s1,pointer s2);
    requires cn_ghost map<integer,integer> a,map<integer,integer> b,integer na,integer nb;
    0<=na && na<2147483647 && 0<=nb && nb<2147483647; 
    take X=each(integer j; 0<=j && j<na+1) { RW<char>(array_shift<char>(s1,j)) }; each(integer j; 0<=j && j<=na) { X[j]==a[j] }; a[na]==0; each(integer j; 0<=j && j<na) { 0<a[j] && a[j]<=127 };
    take Y=each(integer j; 0<=j && j<nb+1) { RW<char>(array_shift<char>(s2,j)) }; each(integer j; 0<=j && j<=nb) { Y[j]==b[j] }; b[nb]==0; each(integer j; 0<=j && j<nb) { 0<b[j] && b[j]<=127 };
    let index=first_hit(a,b,na,nb,0);
    ensures index<0 ? is_null(return) : (!is_null(return) && return==array_shift<char>(s1,index));
    take R=each(integer j; 0<=j && j<na+1) { RW<char>(array_shift<char>(s1,j)) }; each(integer j; 0<=j && j<=na) { R[j]==a[j] }; a[na]==0; each(integer j; 0<=j && j<na) { 0<a[j] && a[j]<=127 };
    take S=each(integer j; 0<=j && j<nb+1) { RW<char>(array_shift<char>(s2,j)) }; each(integer j; 0<=j && j<=nb) { S[j]==b[j] }; b[nb]==0; each(integer j; 0<=j && j<nb) { 0<b[j] && b[j]<=127 };
@*/
typedef struct {
    char** data;
    int size;
} StrArray;
StrArray *malloc_str_array_struct();
/*@ spec malloc_str_array_struct();
    requires true; ensures !is_null(return);
    take D=W<char **>(member_shift<StrArray>(return,data));
    take N=W<int>(member_shift<StrArray>(return,size));
@*/
char **malloc_char_ptr_array(int size);
/*@ spec malloc_char_ptr_array(integer size);
    requires 0<=size && size<2147483647; ensures !is_null(return); take U=each(integer k; 0<=k && k<size) { W<char *>(array_shift<char *>(return,k)) };
@*/
StrArray *filter_by_substring(char** strings, int strings_size, char* substring)
/*@ requires cn_ghost map<integer,map<integer,integer> > rows,map<integer,integer> lens,map<integer,pointer> ptrs,map<integer,integer> pattern,integer size; 0<=strings_size && strings_size<=100 && 0<=size && size<2147483647;
    take A=each(integer r; 0<=r && r<strings_size) { TextRow(array_shift<char *>(strings,r),lens[r],rows[r],ptrs[r]) };
    each(integer r; 0<=r && r<strings_size) { 0<=lens[r] && lens[r]<2147483647 && rows[r][lens[r]]==0 };
    take F=each(integer j; 0<=j && j<size+1) { RW<char>(array_shift<char>(substring,j)) }; each(integer j; 0<=j && j<=size) { F[j]==pattern[j] }; pattern[size]==0; each(integer j; 0<=j && j<size) { 0<pattern[j] && pattern[j]<=127 };
    ensures !is_null(return); take D=RW<char **>(member_shift<StrArray>(return,data)); take N=RW<int>(member_shift<StrArray>(return,size));
    0<=N && N<=strings_size; N==retained(rows,lens,pattern,size,strings_size);
    take B=each(integer r; 0<=r && r<strings_size) { TextRow(array_shift<char *>(strings,r),lens[r],rows[r],ptrs[r]) };
    take G=each(integer j; 0<=j && j<size+1) { RW<char>(array_shift<char>(substring,j)) }; each(integer j; 0<=j && j<=size) { G[j]==pattern[j] }; pattern[size]==0; each(integer j; 0<=j && j<size) { 0<pattern[j] && pattern[j]<=127 };
    take O=each(integer j; 0<=j && j<N) { RW<char *>(array_shift<char *>(D,j)) }; take Unused=each(integer j; N<=j && j<strings_size) { W<char *>(array_shift<char *>(D,j)) };
@*/
{
    StrArray *out = malloc_str_array_struct();
    out->size = 0;
    out->data = malloc_char_ptr_array(strings_size);
    char **data = out->data;
    int output_size = 0;
    char *cur = 0;
    char *hit = 0;
    /*@ unfold retained(rows,lens,pattern,size,0); @*/
    for (int i=0;i<strings_size;i++)
    /*@ inv {strings} unchanged; {strings_size} unchanged; {substring} unchanged; 0<=i && i<=strings_size && 0<=output_size && output_size<=i;
        !is_null(out) && !is_null(data); take D=RW<char **>(member_shift<StrArray>(out,data)); D==data; take N=RW<int>(member_shift<StrArray>(out,size)); N==0;
        take T=each(integer r; 0<=r && r<strings_size) { TextRow(array_shift<char *>(strings,r),lens[r],rows[r],ptrs[r]) };
        take H=each(integer j; 0<=j && j<size+1) { RW<char>(array_shift<char>(substring,j)) }; each(integer j; 0<=j && j<=size) { H[j]==pattern[j] }; pattern[size]==0; each(integer j; 0<=j && j<size) { 0<pattern[j] && pattern[j]<=127 };
        take P=each(integer j; 0<=j && j<output_size) { RW<char *>(array_shift<char *>(data,j)) }; take U=each(integer j; output_size<=j && j<strings_size) { W<char *>(array_shift<char *>(data,j)) };
        output_size==retained(rows,lens,pattern,size,i);
    @*/
    {
        /*@ focus TextRow, i; @*/
        /*@ instantiate i; @*/
        /*@ unfold retained(rows,lens,pattern,size,i+1); @*/

        cur = strings[i];
        hit = strstr(cur, substring /*@ rows[i], pattern, lens[i], size @*/) ;
        /*@ instantiate lens[i]; @*/
        if (hit != 0) {
            /*@ focus W<char *>, output_size; @*/
            data[output_size] = cur;
            /*@ focus RW<char *>, output_size; @*/
            output_size = output_size + 1;
        } else {
        }
    }
    out->size = output_size;
    return out;
}

#include "string.h"
/*@ spec strlen(pointer s);
    requires cn_ghost integer size;
        0<=size && size<2147483647;
        take B=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(s,k)) };
        B[size]==0; each(integer k; 0<=k && k<size) { 0<B[k] && B[k]<=127 };
    ensures take R=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(s,k)) };
        R==B; return==size;
@*/
/*@ predicate (pointer) TextRow(pointer cell,integer size,map<integer,integer> bytes,pointer ptr) {
    take P=RW<const char *>(cell); assert(P==ptr);
    take B=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(P,k)) };
    assert(B[size]==0); assert(each(integer k; 0<=k && k<size) { 0<B[k] && B[k]<=127 });
    assert(each(integer k; 0<=k && k<=size) { B[k]==bytes[k] });
    assert(each(integer k; 0<=k && k<size) { 0<bytes[k] && bytes[k]<=127 });
    return P;
} @*/
const char* longest(const char** strings, int strings_size)
/*@ requires cn_ghost map<integer,integer> sizes, map<integer,map<integer,integer> > rows, map<integer,pointer> ptrs, map<pointer,integer> index_of;
    0<=strings_size && strings_size<=100;
    take Initial=each(integer k; 0<=k && k<strings_size) { TextRow(array_shift<const char *>(strings,k),sizes[k],rows[k],ptrs[k]) };
    each(integer k; 0<=k && k<strings_size) { 0<=sizes[k] && sizes[k]<2147483647 && rows[k][sizes[k]]==0 };
    each(integer k; 0<=k && k<strings_size) { index_of[ptrs[k]]==k };
    ensures let index=index_of[return];
    strings_size==0 ? is_null(return) : (0<=index && index<strings_size && return==ptrs[index]);
    each(integer j; 0<=j && j<strings_size) { sizes[j]<=sizes[index] };
    each(integer j; 0<=j && j<strings_size && j<index) { sizes[j]<sizes[index] };
    take R=each(integer k; 0<=k && k<strings_size) { TextRow(array_shift<const char *>(strings,k),sizes[k],rows[k],ptrs[k]) };
@*/
{
    if (strings_size == 0) {
        return 0;
    }
    int best = -1;
    int best_idx = -1;
    int len = 0;
    const char* cur = 0;
    for (int i=0;i<strings_size;i++)
    /*@ inv {strings} unchanged; {strings_size} unchanged;
        take R=each(integer k; 0<=k && k<strings_size) { TextRow(array_shift<const char *>(strings,k),sizes[k],rows[k],ptrs[k]) };
        0<strings_size && strings_size<=100; 0<=i && i<=strings_size;
        (i==0 && best==-1 && best_idx==-1) || (0<i && 0<=best_idx && best_idx<i && best==sizes[best_idx] && 0<=best);
        each(integer j; 0<=j && j<i) { sizes[j]<=best };
        each(integer j; 0<=j && j<best_idx) { sizes[j]<best };
    @*/
    {
        /*@ focus TextRow, i; @*/
        /*@ instantiate i; @*/
        cur = strings[i];
        len = (int)strlen(cur /*@ sizes[i] @*/) ;
        if (len > best) {
            best = len;
            best_idx = i;
        }
    }
    /*@ focus TextRow, best_idx; @*/
    /*@ instantiate best_idx; @*/
    return strings[best_idx];
}

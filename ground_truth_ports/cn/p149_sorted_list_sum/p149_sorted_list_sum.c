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
    take P=RW<char *>(cell); assert(P==ptr);
    take B=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(P,k)) };
    assert(B[size]==0); assert(each(integer k; 0<=k && k<size) { 0<B[k] && B[k]<=127 });
    assert(each(integer k; 0<=k && k<=size) { B[k]==bytes[k] });
    assert(each(integer k; 0<=k && k<size) { 0<bytes[k] && bytes[k]<=127 });
    return P;
} @*/
/*@ function [rec] (integer) cmp_bytes(map<integer,integer> a,map<integer,integer> b,integer j) {
    a[j]==0 || a[j]!=b[j] ? a[j]-b[j] : cmp_bytes(a,b,j+1)
}
@*/
/*@ spec strcmp(pointer s1,pointer s2);
    requires cn_ghost map<integer,integer> a,map<integer,integer> b,integer na,integer nb;
    0<=na && na<2147483647 && 0<=nb && nb<2147483647;
    take X=each(integer u; 0<=u && u<=na) { RW<char>(array_shift<char>(s1,u)) }; each(integer u; 0<=u && u<=na) { X[u]==a[u] }; a[na]==0; each(integer u; 0<=u && u<na) { 0<a[u] && a[u]<=127 };
    take Y=each(integer u; 0<=u && u<=nb) { RW<char>(array_shift<char>(s2,u)) }; each(integer u; 0<=u && u<=nb) { Y[u]==b[u] }; b[nb]==0; each(integer u; 0<=u && u<nb) { 0<b[u] && b[u]<=127 };
    ensures return==cmp_bytes(a,b,0);
    take R=each(integer u; 0<=u && u<=na) { RW<char>(array_shift<char>(s1,u)) }; each(integer u; 0<=u && u<=na) { R[u]==a[u] }; a[na]==0; each(integer u; 0<=u && u<na) { 0<a[u] && a[u]<=127 };
    take S=each(integer u; 0<=u && u<=nb) { RW<char>(array_shift<char>(s2,u)) }; each(integer u; 0<=u && u<=nb) { S[u]==b[u] }; b[nb]==0; each(integer u; 0<=u && u<nb) { 0<b[u] && b[u]<=127 };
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
/*@ function [rec] (integer) retained(map<integer,integer> lens,integer n) {
    n<=0 ? 0 : retained(lens,n-1)+(rem(lens[n-1],2)==0 ? 1 : 0)
} @*/
int cmp_word(const void *a, const void *b)
/*@ requires cn_ghost integer na,integer nb,map<integer,integer> aa,map<integer,integer> bb;
    0<=na && na<2147483647 && 0<=nb && nb<2147483647;
    take X=RW<char *>(a); take Y=RW<char *>(b);
    take U=each(integer z; 0<=z && z<=na) { RW<char>(array_shift<char>(X,z)) }; each(integer z; 0<=z && z<=na) { U[z]==aa[z] };
    take V=each(integer z; 0<=z && z<=nb) { RW<char>(array_shift<char>(Y,z)) }; each(integer z; 0<=z && z<=nb) { V[z]==bb[z] };
    aa[na]==0 && bb[nb]==0;
    each(integer z; 0<=z && z<na) { 0<aa[z] && aa[z]<=127 };
    each(integer z; 0<=z && z<nb) { 0<bb[z] && bb[z]<=127 };
    ensures return==(na==nb ? cmp_bytes(aa,bb,0) : na-nb);
    take XX=RW<char *>(a); XX==X; take YY=RW<char *>(b); YY==Y;
    take UU=each(integer z; 0<=z && z<=na) { RW<char>(array_shift<char>(X,z)) }; each(integer z; 0<=z && z<=na) { UU[z]==aa[z] };
    take VV=each(integer z; 0<=z && z<=nb) { RW<char>(array_shift<char>(Y,z)) }; each(integer z; 0<=z && z<=nb) { VV[z]==bb[z] };
@*/
{
    const char *x = *(const char **)a;
    const char *y = *(const char **)b;
    /*@ instantiate na; @*/
    int lx = (int)strlen(x /*@ na @*/);
    /*@ instantiate nb; @*/
    int ly = (int)strlen(y /*@ nb @*/);
    if (lx != ly) {
        return lx - ly;
    }
    return strcmp(x, y /*@ aa, bb, na, nb @*/);
}
void qsort(char **base, int nmemb, int elem_size,
int (*compar)(const void *, const void *))
;
/*@ spec qsort(pointer base,integer nmemb,integer elem_size,pointer compar);
    requires cn_ghost integer capacity; !is_null(base); 0<=nmemb && nmemb<=capacity && capacity<2147483647;
    elem_size==sizeof<char *>;
    take P=each(integer z; 0<=z && z<nmemb) { RW<char *>(array_shift<char *>(base,z)) }; take U=each(integer z; nmemb<=z && z<capacity) { W<char *>(array_shift<char *>(base,z)) };
    ensures take R=each(integer z; 0<=z && z<nmemb) { RW<char *>(array_shift<char *>(base,z)) }; take T=each(integer z; nmemb<=z && z<capacity) { W<char *>(array_shift<char *>(base,z)) };
@*/
StrArray *sorted_list_sum(char** lst, int lst_size)
/*@ requires cn_ghost map<integer,integer> lens,map<integer,map<integer,integer> > rows,map<integer,pointer> ptrs;
    0<=lst_size && lst_size<=100;
    each(integer z; 0<=z && z<lst_size) { 0<=lens[z] && lens[z]<2147483647 };
    take InitialRows=each(integer z; 0<=z && z<lst_size) { TextRow(array_shift<char *>(lst,z),lens[z],rows[z],ptrs[z]) };
    ensures !is_null(return); take D=RW<char **>(member_shift<StrArray>(return,data)); !is_null(D);
    take N=RW<int>(member_shift<StrArray>(return,size)); 0<=N && N<=lst_size && N==retained(lens,lst_size);
    take FinalRows=each(integer z; 0<=z && z<lst_size) { TextRow(array_shift<char *>(lst,z),lens[z],rows[z],ptrs[z]) };
    take P=each(integer z; 0<=z && z<N) { RW<char *>(array_shift<char *>(D,z)) }; take U=each(integer z; N<=z && z<lst_size) { W<char *>(array_shift<char *>(D,z)) };
@*/
{
    StrArray *out = malloc_str_array_struct();
    out->size = 0;
    out->data = malloc_char_ptr_array(lst_size);
    char **data = out->data;
    int output_size = 0;
    char *cur = 0;
    int len = 0;
    /*@ unfold retained(lens,0); @*/
    for (int i = 0; i < lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; !is_null(out) && !is_null(data); 0<=i && i<=lst_size;
        0<=output_size && output_size<=i && output_size==retained(lens,i);
        take D=RW<char **>(member_shift<StrArray>(out,data)); D==data;
        take N=RW<int>(member_shift<StrArray>(out,size)); N==0;
        take T=each(integer z; 0<=z && z<lst_size) { TextRow(array_shift<char *>(lst,z),lens[z],rows[z],ptrs[z]) };
        take P=each(integer z; 0<=z && z<output_size) { RW<char *>(array_shift<char *>(data,z)) }; take U=each(integer z; output_size<=z && z<lst_size) { W<char *>(array_shift<char *>(data,z)) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus TextRow, i; @*/
        /*@ unfold retained(lens,i+1); @*/
        cur = lst[i];
        len = (int)strlen(cur /*@ lens[i] @*/) ;
        if (len % 2 == 0) {
            /*@ focus W<char *>, output_size; @*/
            data[output_size] = cur;
            /*@ focus RW<char *>, output_size; @*/
            output_size = output_size + 1;
        } else {
        }
    }
    qsort(data, output_size, sizeof(char *), cmp_word /*@ lst_size @*/)
    ;
    out->size = output_size;
    return out;
}

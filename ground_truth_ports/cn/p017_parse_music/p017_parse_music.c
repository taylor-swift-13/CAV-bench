typedef struct {
    int* data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct();
/*@ spec malloc_int_array_struct();
    requires true;
    ensures !is_null(return);
        take D = W<int *>(member_shift<IntArray>(return,data));
        take N = W<int>(member_shift<IntArray>(return,size));
@*/

int *malloc_int_array(int size);
/*@ spec malloc_int_array(integer size);
    requires 0 <= size && size < 2147483647;
    ensures !is_null(return); take U = each (integer k; 0 <= k && k < size) { W<int>(array_shift<int>(return, k)) };
@*/

int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) advance(integer st, integer ch) {
    ch==32 ? 0 : (st==0 && ch==111 ? 1 : (st==0 && ch==46 ? 3 :
    (st==1 && ch==124 ? 2 : (st==3 && ch==124 ? 4 : 5))))
}
function (integer) note(integer st) { st==1 ? 4 : (st==2 ? 2 : (st==4 ? 1 : 0)) }
function [rec] (integer) scanner(map<integer,integer> a,integer k) {
    k<=0 ? 0 : advance(scanner(a,k-1),a[k-1])
}
function (integer) emitted(map<integer,integer> a,integer k) {
    a[k]==32 ? note(scanner(a,k)) : 0
}
function [rec] (integer) count_notes(map<integer,integer> a,integer k) {
    k<=0 ? 0 : count_notes(a,k-1)+(emitted(a,k-1)!=0 ? 1 : 0)
} @*/
IntArray *p017_parse_music(char *music_string)
/*@ requires cn_ghost integer len; 0<=len && len+1<2147483647;
    take A=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(music_string,j)) };
    A[len]==0; each(integer j; 0<=j && j<len) { 0<A[j] && A[j]<=127 };
    ensures !is_null(return);
    take D=RW<int *>(member_shift<IntArray>(return,data));
    take N=RW<int>(member_shift<IntArray>(return,size));
    let prefix=count_notes(A,len); let last=note(scanner(A,len));
    N==prefix+(last!=0 ? 1 : 0); 0<=N && N<=len+1;
    take O=each(integer j; 0<=j && j<N) { RW<int>(array_shift<int>(D,j)) };
    take U=each(integer j; N<=j && j<len+1) { W<int>(array_shift<int>(D,j)) };
    each(integer j; 0<=j && j<len && emitted(A,j)!=0) { 0<=count_notes(A,j) && count_notes(A,j)<prefix && O[count_notes(A,j)]==emitted(A,j) };
    last==0 || O[prefix]==last;
    take B=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(music_string,j)) }; each(integer j; 0<=j && j<=len) { B[j]==A[j] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    int n = strlen(music_string /*@ len @*/) ;
    out->size = 0;
    out->data = malloc_int_array(n + 1);
    int *data = out->data;
    int state = 0;
    int i;
    /*@ unfold scanner(A,0); @*/
    /*@ unfold count_notes(A,0); @*/
    for (i = 0; i < n; i++)
    /*@ inv {music_string} unchanged; n==len; 0<=i && i<=n;
        state==scanner(A,i); !is_null(out); !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N=RW<int>(member_shift<IntArray>(out,size)); N==count_notes(A,i); 0<=N && N<=i;
        take B=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(music_string,j)) }; B==A;
        take P=each(integer j; 0<=j && j<N) { RW<int>(array_shift<int>(data,j)) };
        take Spare=each(integer j; N<=j && j<len+1) { W<int>(array_shift<int>(data,j)) };
        each(integer j; 0<=j && j<i && emitted(A,j)!=0) { 0<=count_notes(A,j) && count_notes(A,j)<N && P[count_notes(A,j)]==emitted(A,j) };
    @*/
    {
        /*@ unfold scanner(A,i+1); @*/
        /*@ unfold count_notes(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (music_string[i] == 32) {
            if (state == 1) {
                /*@ focus W<int>, count_notes(A,i); @*/
                data[out->size] = 4;
                /*@ focus RW<int>, count_notes(A,i); @*/
                out->size = out->size + 1;
            } else if (state == 2) {
                /*@ focus W<int>, count_notes(A,i); @*/
                data[out->size] = 2;
                /*@ focus RW<int>, count_notes(A,i); @*/
                out->size = out->size + 1;
            } else if (state == 4) {
                /*@ focus W<int>, count_notes(A,i); @*/
                data[out->size] = 1;
                /*@ focus RW<int>, count_notes(A,i); @*/
                out->size = out->size + 1;
            }
            state = 0;
        } else {
            if (state == 0 && music_string[i] == 111) {
                state = 1;
            } else if (state == 0 && music_string[i] == 46) {
                state = 3;
            } else if (state == 1 && music_string[i] == 124) {
                state = 2;
            } else if (state == 3 && music_string[i] == 124) {
                state = 4;
            } else {
                state = 5;
            }
        }
    }
    if (state == 1) {
        /*@ focus W<int>, count_notes(A,len); @*/
        data[out->size] = 4;
        /*@ focus RW<int>, count_notes(A,len); @*/
        out->size = out->size + 1;
    } else if (state == 2) {
        /*@ focus W<int>, count_notes(A,len); @*/
        data[out->size] = 2;
        /*@ focus RW<int>, count_notes(A,len); @*/
        out->size = out->size + 1;
    } else if (state == 4) {
        /*@ focus W<int>, count_notes(A,len); @*/
        data[out->size] = 1;
        /*@ focus RW<int>, count_notes(A,len); @*/
        out->size = out->size + 1;
    }
    return out;
}

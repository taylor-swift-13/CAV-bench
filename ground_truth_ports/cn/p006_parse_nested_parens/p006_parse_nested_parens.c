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
/*@ function [rec] (integer) balance(map<integer,integer> a,integer k) {
    k<=0 ? 0 : balance(a,k-1)+(a[k-1]==40 ? 1 : (a[k-1]==41 ? -1 : 0))
}
function (boolean) active(map<integer,integer> a,integer k) { 0<k && a[k-1]!=32 }
function [rec] (integer) level_at(map<integer,integer> a,integer k) {
    k<=0 || a[k-1]==32 ? 0 : (a[k-1]==40 ? level_at(a,k-1)+1 :
                               (level_at(a,k-1)>0 ? level_at(a,k-1)-1 : 0))
}
function [rec] (integer) peak(map<integer,integer> a,integer k) {
    k<=0 || a[k-1]==32 ? 0 : (a[k-1]==40 && level_at(a,k-1)+1>peak(a,k-1) ? level_at(a,k-1)+1 : peak(a,k-1))
}
function (boolean) closes(map<integer,integer> a,integer j) { a[j]==32 && active(a,j) }
function [rec] (integer) groups(map<integer,integer> a,integer k) {
    k<=0 ? 0 : groups(a,k-1)+(closes(a,k-1) ? 1 : 0)
} @*/
IntArray *p006_parse_nested_parens(char *paren_string)
/*@ requires cn_ghost integer len; 0<=len && len+1<2147483647;
    take A=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(paren_string,j)) };
    A[len]==0; each(integer j; 0<=j && j<len) { A[j]==32 || A[j]==40 || A[j]==41 };
    balance(A,len)==0; each(integer j; 0<=j && j<=len) { 0<=balance(A,j) };
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); take N=RW<int>(member_shift<IntArray>(return,size));
    let prefix=groups(A,len); N==prefix+(active(A,len) ? 1 : 0); 0<=N && N<=len;
    take O=each(integer j; 0<=j && j<N) { RW<int>(array_shift<int>(D,j)) }; take U=each(integer j; N<=j && j<len) { W<int>(array_shift<int>(D,j)) };
    each(integer j; 0<=j && j<len && closes(A,j)) { 0<=groups(A,j) && groups(A,j)<prefix && O[groups(A,j)]==peak(A,j) };
    !active(A,len) || O[prefix]==peak(A,len);
    take B=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(paren_string,j)) }; each(integer j; 0<=j && j<=len) { B[j]==A[j] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    int n = strlen(paren_string /*@ len @*/) ;
    out->size = 0;
    out->data = malloc_int_array(n);
    int *data = out->data;
    int level = 0;
    int max_level = 0;
    int in_group = 0;
    int i;
    /*@ unfold groups(A,0); @*/
    /*@ unfold level_at(A,0); @*/
    /*@ unfold peak(A,0); @*/
    for (i = 0; i < n; i++)
    /*@ inv {paren_string} unchanged; n==len; 0<=i && i<=n; !is_null(out); !is_null(data);
        in_group==(active(A,i) ? 1 : 0); level==level_at(A,i); max_level==peak(A,i);
        0<=level && level<=max_level && max_level<=i; in_group!=0 || max_level==0;
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N=RW<int>(member_shift<IntArray>(out,size)); N==groups(A,i); 0<=N && N+in_group<=i;
        take B=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(paren_string,j)) }; B==A;
        take P=each(integer j; 0<=j && j<N) { RW<int>(array_shift<int>(data,j)) };
        take T=each(integer j; N<=j && j<len) { W<int>(array_shift<int>(data,j)) };
        each(integer j; 0<=j && j<i && closes(A,j)) { 0<=groups(A,j) && groups(A,j)<N && P[groups(A,j)]==peak(A,j) };
    @*/
    {
        /*@ unfold groups(A,i+1); @*/
        /*@ unfold level_at(A,i+1); @*/
        /*@ unfold peak(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (paren_string[i] == 32) {
            if (in_group) {
                /*@ focus W<int>, groups(A,i); @*/
                data[out->size] = max_level;
                /*@ focus RW<int>, groups(A,i); @*/
                out->size = out->size + 1;
                level = 0;
                max_level = 0;
                in_group = 0;
            }
        } else {
            in_group = 1;
            if (paren_string[i] == 40) {
                level = level + 1;
                if (level > max_level) {
                    max_level = level;
                }
            } else {
                if (level > 0) {
                    level = level - 1;
                }
            }
        }
    }
    if (in_group) {
        /*@ focus W<int>, groups(A,len); @*/
        data[out->size] = max_level;
        /*@ focus RW<int>, groups(A,len); @*/
        out->size = out->size + 1;
    }
    return out;
}

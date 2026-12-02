/*@ function [rec] (integer) below(map<integer,integer> a,integer n,integer value) {
    n<=0 ? 0 : below(a,n-1,value)+(a[n-1]<value ? 1 : 0)
}
function (boolean) ranked(map<integer,integer> a,integer n,integer pos,integer value) {
    below(a,n,value)<=pos && pos<below(a,n,value+1)
}
 function [rec] (integer) minimum(map<integer,integer> a,integer n) {
    n<=0 ? 0 : (n==1 ? a[0] : (a[n-1]<minimum(a,n-1) ? a[n-1] : minimum(a,n-1)))
}
function (integer) copies_min(map<integer,integer> a,integer n) { below(a,n,minimum(a,n)+1) }
@*/
void sort_int_array(int *array, int init_size,int size,int ascending);
/*@ spec sort_int_array(pointer array,integer init_size,integer size,integer ascending);
    requires cn_ghost map<integer,integer> a; !is_null(array); 0<=init_size && init_size<=size && size<2147483647;
    take X=each(integer j; 0<=j && j<init_size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<init_size) { X[j]==a[j] };
    take T=each(integer j; init_size<=j && j<size) { W<int>(array_shift<int>(array,j)) };
    ensures take Y=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) }; each(integer j; 0<=j && j<size) { -2147483648<=Y[j] && Y[j]<=2147483647 };
    each(integer j; 0<=j && j<init_size) { ascending==0 || ranked(a,init_size,j,Y[j]) };
    each(integer v; true) { below(Y,init_size,v)==below(a,init_size,v) };
    let count=copies_min(a,init_size);
    init_size<=0 || (1<=count && count<=init_size);
    each(integer j; 0<=j && j<init_size && ascending!=0) { (Y[j]==minimum(a,init_size))==(j<count) };

@*/
int p090_next_smallest(int *lst, int lst_size)
/*@ requires 0<=lst_size && lst_size<2147483647; lst_size<=1 || !is_null(lst);
    take A=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) };
    ensures take B=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) };
    let bound=copies_min(A,lst_size);
    (lst_size<=1 || bound==lst_size) ? return==-1 : ranked(A,lst_size,bound,return);
@*/
{
    int i;
    if (lst_size <= 1) {
        return -1;
    }
    sort_int_array(lst, lst_size, lst_size, 1 /*@ A @*/);
    for (i = 1; i < lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; 1<lst_size;
        let bound=copies_min(A,lst_size); 1<=i && i<=bound && bound<=lst_size;
        take S=each(integer j; 0<=j && j<lst_size) { RW<int>(array_shift<int>(lst,j)) };
        each(integer j; 0<=j && j<lst_size) { -2147483648<=S[j] && S[j]<=2147483647 };
        each(integer j; 0<=j && j<lst_size) { ranked(A,lst_size,j,S[j]) };
        each(integer j; 0<=j && j<lst_size) { (S[j]==minimum(A,lst_size))==(j<bound) };
    @*/
    {
        /*@ instantiate (i-1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i-1; @*/
        /*@ focus RW<int>, i; @*/
        if (lst[i] != lst[i - 1]) {
            return lst[i];
        }
    }
    return -1;
}

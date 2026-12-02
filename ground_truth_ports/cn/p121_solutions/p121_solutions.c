/*@ function (integer) term(map<integer,integer> a, integer n, integer j) { (0 < a[2*j] && rem(a[2*j],2) == 1) ? a[2*j] : 0 }
function [rec] (integer) remaining_sum(map<integer,integer> a, integer n, integer j, integer limit) {
    j >= limit ? 0 : term(a,n,j) + remaining_sum(a,n,j+1,limit)
}
function [rec] (boolean) safe_steps(map<integer,integer> a, integer n, integer j, integer limit, integer v) {
    j >= limit ? true : -2147483648 <= v && v <= 2147483647 &&
        -2147483648 <= v+a[2*j] && v+a[2*j] <= 2147483647 &&
        safe_steps(a,n,j+1,limit,v+term(a,n,j))
}
@*/
int p121_solutions(int *lst, int lst_size)
/*@ requires 1 <= lst_size && lst_size < 2147483647;
    take A = each (integer j; 0 <= j && j < lst_size) { RW<int>(array_shift<int>(lst,j)) };
    each (integer j; 0 <= j && j < lst_size) { -2147483648 <= A[j] && A[j] <= 2147483647 };
    safe_steps(A,lst_size,0,(lst_size+1)/2,0);
    ensures take B = each (integer j; 0 <= j && j < lst_size) { RW<int>(array_shift<int>(lst,j)) };
    each (integer j; 0 <= j && j < lst_size) { B[j] == A[j] };
    return == remaining_sum(A,lst_size,0,(lst_size+1)/2);
@*/
{
    int s = 0;
    int i;
    for (i = 0; i * 2 < lst_size; i++)
    /*@ inv {lst} unchanged; {lst_size} unchanged; 0 <= i && i <= (lst_size+1)/2;
        take B = each (integer j; 0 <= j && j < lst_size) { RW<int>(array_shift<int>(lst,j)) }; B == A;
        s + remaining_sum(A,lst_size,i,(lst_size+1)/2) == remaining_sum(A,lst_size,0,(lst_size+1)/2);
        safe_steps(A,lst_size,i,(lst_size+1)/2,s);
    @*/
    {
        /*@ unfold remaining_sum(A,lst_size,i,(lst_size+1)/2); @*/
        /*@ unfold safe_steps(A,lst_size,i,(lst_size+1)/2,s); @*/
        /*@ focus RW<int>, 2*i; @*/
        /*@ instantiate 2*i; @*/
        if (lst[i * 2] % 2 == 1) s += lst[i * 2];
    }
    /*@ unfold remaining_sum(A,lst_size,i,(lst_size+1)/2); @*/
    return s;
}

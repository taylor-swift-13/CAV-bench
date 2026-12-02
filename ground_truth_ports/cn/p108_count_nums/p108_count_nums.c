/*@ function [rec] (integer) digit_score(integer x,integer acc) {
    x<10 ? acc-x : digit_score(x/10,acc+(rem(x,10)))
} @*/
/*@ function (integer) selected(integer x) {
    x>0 ? 1 : (digit_score(-x,0)>0 ? 1 : 0)
} @*/
int abs(int x)
/*@ requires -2147483648<x; ensures return==(x<0 ? -x : x); @*/

{
    if (x < 0) return -x;
    else return x;
}
/*@ function [rec] (integer) selected_count(map<integer,integer> a,integer k) {
    k<=0 ? 0 : selected_count(a,k-1)+selected(a[k-1])
} @*/
int p108_count_nums(int* n, int n_size)
/*@ requires 0<=n_size && n_size<2147483647;
    take A = each (integer k; 0<=k && k<n_size) { RW<int>(array_shift<int>(n,k)) };
    each (integer k; 0<=k && k<n_size) { -2147483648<A[k] && A[k]<=2147483647 };
    ensures return==selected_count(A,n_size);
    take B = each (integer k; 0<=k && k<n_size) { RW<int>(array_shift<int>(n,k)) }; each(integer k; 0<=k && k<n_size) { B[k]==A[k] };
@*/
{
    int num=0;
    int i;
    /*@ unfold selected_count(A,0); @*/
    for (i=0;i<n_size;i++)
    /*@ inv {n} unchanged; {n_size} unchanged;
        take B = each (integer k; 0<=k && k<n_size) { RW<int>(array_shift<int>(n,k)) }; B==A;
        0<=i && i<=n_size && 0<=num && num<=i && num==selected_count(A,i);
    @*/
    {
        /*@ unfold selected_count(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        if (n[i]>0) num+=1;
        else
        {
            int sum=0;
            int w;
            w=abs(n[i]);
            while (w>=10)
    /*@ inv {n} unchanged; {n_size} unchanged;
        take B = each (integer k; 0<=k && k<n_size) { RW<int>(array_shift<int>(n,k)) }; B==A;
        A[i]<=0 && 0<=w && 0<=sum && sum+w<=2147483647 && digit_score(w,sum)==digit_score(-A[i],0) && i<n_size && 0<=i && i<=n_size && 0<=num && num<=i && num==selected_count(A,i) && selected_count(A,i+1)==num+selected(A[i]);
    @*/
    {
        /*@ unfold digit_score(w,sum); @*/
                sum+=w%10;
                w=w/10;
            }
            /*@ unfold digit_score(w,sum); @*/
            sum-=w;
            if (sum>0) num+=1;
        }
    }
    return num;
}

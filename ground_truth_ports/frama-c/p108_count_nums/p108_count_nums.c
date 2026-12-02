/*@ logic integer digit_score(integer x,integer acc) =
    x<10 ? acc-x : digit_score(x/10,acc+(x%10)); */
/*@ logic integer selected(integer x) =
    x>0 ? 1 : (digit_score(-x,0)>0 ? 1 : 0); */
/*@ requires -2147483648<x; assigns \nothing; ensures \result==(x<0 ? -x : x); */
int abs(int x)

{
    if (x < 0) return -x;
    else return x;
}
/*@ logic integer selected_count{L}(int * a,integer k) =
    k<=0 ? 0 : selected_count(a,k-1)+selected(a[k-1]); */
/*@ requires 0<=n_size<2147483647;
    requires \valid(n+(0..n_size-1)) && \initialized(n+(0..n_size-1));
    requires \forall integer k; 0<=k<n_size ==> -2147483648<n[k];
    assigns \nothing; ensures \result==selected_count(n,n_size);
*/
int p108_count_nums(int* n, int n_size)
{
    int num=0;
    int i;
    /*@ loop invariant 0<=i && i<=n_size && 0<=num && num<=i && num==selected_count(n,i);
        loop assigns i,num; loop variant n_size-i; */
    for (i=0;i<n_size;i++) {
        /*@ assert selected_count(n,i+1)==num+selected(n[i]); */
        if (n[i]>0) num+=1;
        else
        {
            int sum=0;
            int w;
            w=abs(n[i]);
            /*@ loop invariant n[i]<=0 && 0<=w && 0<=sum && sum+w<=2147483647 && digit_score(w,sum)==digit_score(-n[i],0);
        loop assigns w,sum; loop variant w; */
    while (w>=10) {
        /*@ assert digit_score(w,sum)==digit_score(w/10,sum+w%10); */
                sum+=w%10;
                w=w/10;
            }
            sum-=w;
            if (sum>0) num+=1;
        }
    }
    return num;
}

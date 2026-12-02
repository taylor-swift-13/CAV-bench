/*@ logic integer trial(integer x,integer j) =
    j<2 || x<=1 ? 0 : (j>x/j ? 1 : (x%j==0 ? 0 : trial(x,j+1))); */
/*@ logic integer prime_max{L}(int * a,integer i) =
    i<=0 ? 0 : ((a[i-1]>prime_max(a,i-1) && a[i-1]>1 && trial(a[i-1],2)==1) ? a[i-1] : prime_max(a,i-1)); */
/*@ logic integer dsum(integer x) =
    x<=0 ? 0 : x%10+dsum(x/10); */
/*@ requires 0<=lst_size<2147483647;
    requires \valid(lst+(0..lst_size-1)) && \initialized(lst+(0..lst_size-1));
    requires \forall integer k; 0<=k<lst_size ==> 0<=lst[k];
    assigns \nothing; ensures \result==dsum(prime_max(lst,lst_size));
*/
int p094_skjkasdkd(int* lst, int lst_size)
{
    int largest=0;
    int i;
    /*@ loop invariant 0<=i && i<=lst_size && 0<=largest && largest<=2147483647 && largest==prime_max(lst,i);
        loop assigns i,largest; loop variant lst_size-i; */
    for (i=0;i<lst_size;i++) {
        /*@ assert prime_max(lst,i+1)==((lst[i]>largest && lst[i]>1 && trial(lst[i],2)==1) ? lst[i] : largest); */
        if (lst[i]>largest && lst[i]>1)
        {
            int x = lst[i];
            int prime=1;
            int j;
            /*@ loop invariant 1<x && x<=2147483647 && 2<=j && j<=46341 && (prime==0 || prime==1) && trial(x,2)==(prime==0 ? 0 : trial(x,j));
        loop assigns j,prime; loop variant 46341-j; */
    for (j=2;j<=x/j;j++) {
        /*@ assert trial(x,j)==(x%j==0 ? 0 : trial(x,j+1)); */
                if (x%j==0) prime=0;
            }
            if (prime) largest=x;
        }
    }
    int sum=0;
    /*@ loop invariant 0<=largest && 0<=sum && sum+largest<=2147483647 && sum+dsum(largest)==dsum(prime_max(lst,lst_size));
        loop assigns sum,largest; loop variant largest; */
    while (largest > 0) {
        /*@ assert dsum(largest)==largest%10+dsum(largest/10); */
        sum += largest % 10;
        largest /= 10;
    }
    return sum;
}

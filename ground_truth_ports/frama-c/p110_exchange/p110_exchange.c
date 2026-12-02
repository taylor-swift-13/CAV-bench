/*@ logic integer evens{L}(int *a, integer n) =
    n<=0 ? 0 : evens(a,n-1)+(a[n-1]%2==0 ? 1 : 0); */
/*@ requires 0 < lst1_size && 0 < lst2_size && lst1_size+lst2_size < 2147483647;
    requires \valid(lst1+(0..lst1_size-1)) && \initialized(lst1+(0..lst1_size-1));
    requires \valid(lst2+(0..lst2_size-1)) && \initialized(lst2+(0..lst2_size-1));
    requires \separated(lst1+(0..lst1_size-1),lst2+(0..lst2_size-1));
    requires \forall integer k; 0<=k<lst1_size ==> lst1[k]>=0;
    requires \forall integer k; 0<=k<lst2_size ==> lst2[k]>=0;
    assigns \nothing;
    ensures (\result==1) <==> (lst1_size-evens(lst1,lst1_size)<=evens(lst2,lst2_size));
*/
int p110_exchange(int* lst1, int lst1_size, int* lst2, int lst2_size)
{
    int num = 0;
    /*@ loop invariant 0<=i<=lst1_size && 0<=num<=i;
        loop invariant num==evens(lst1,i);
        loop assigns i,num;
        loop variant lst1_size-i;
    */
    for (int i = 0; i < lst1_size; i++) {
        /*@ assert evens(lst1,i+1)==evens(lst1,i)+(lst1[i]%2==0 ? 1 : 0); */
        if (lst1[i] % 2 == 0) {
            num += 1;
        }
    }
    /*@ loop invariant 0<=i<=lst2_size && 0<=num<=lst1_size+i;
        loop invariant num==evens(lst1,lst1_size)+evens(lst2,i);
        loop assigns i,num;
        loop variant lst2_size-i;
    */
    for (int i = 0; i < lst2_size; i++) {
        /*@ assert evens(lst2,i+1)==evens(lst2,i)+(lst2[i]%2==0 ? 1 : 0); */
        if (lst2[i] % 2 == 0) {
            num += 1;
        }
    }
    if (num >= lst1_size) return 1;
    return 0;
}

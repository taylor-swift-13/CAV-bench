/*@ function [rec] (integer) evens(map<integer,integer> a, integer n) {
    n<=0 ? 0 : evens(a,n-1)+(rem(a[n-1],2)==0 ? 1 : 0)
} @*/
int p110_exchange(int* lst1, int lst1_size, int* lst2, int lst2_size)
/*@ requires 0<lst1_size && 0<lst2_size && lst1_size+lst2_size<2147483647;
    take A1 = each (integer k; 0<=k && k<lst1_size) { RW<int>(array_shift<int>(lst1,k)) };
    each (integer k; 0<=k && k<lst1_size) {0<=A1[k] && A1[k]<=2147483647};
    take A2 = each (integer k; 0<=k && k<lst2_size) { RW<int>(array_shift<int>(lst2,k)) };
    each (integer k; 0<=k && k<lst2_size) {0<=A2[k] && A2[k]<=2147483647};
    ensures (return==1)==(lst1_size-evens(A1,lst1_size)<=evens(A2,lst2_size));
    take B1 = each (integer k; 0<=k && k<lst1_size) { RW<int>(array_shift<int>(lst1,k)) }; each (integer k; 0<=k && k<lst1_size) { B1[k]==A1[k] };
    take B2 = each (integer k; 0<=k && k<lst2_size) { RW<int>(array_shift<int>(lst2,k)) }; each (integer k; 0<=k && k<lst2_size) { B2[k]==A2[k] };
@*/
{
    int num = 0;
    /*@ unfold evens(A1,0); @*/
    for (int i = 0; i < lst1_size; i++)
    /*@ inv {lst1} unchanged; {lst2} unchanged; {lst1_size} unchanged; {lst2_size} unchanged;
    take B1 = each (integer k; 0<=k && k<lst1_size) { RW<int>(array_shift<int>(lst1,k)) }; B1==A1;
    take B2 = each (integer k; 0<=k && k<lst2_size) { RW<int>(array_shift<int>(lst2,k)) }; B2==A2;
        0<=i && i<=lst1_size; 0<=num && num<=i; num==evens(A1,i);
    @*/
    {
        /*@ unfold evens(A1,i+1); @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        if (lst1[i] % 2 == 0) {
            num += 1;
        }
    }
    /*@ unfold evens(A2,0); @*/
    for (int i = 0; i < lst2_size; i++)
    /*@ inv {lst1} unchanged; {lst2} unchanged; {lst1_size} unchanged; {lst2_size} unchanged;
    take B1 = each (integer k; 0<=k && k<lst1_size) { RW<int>(array_shift<int>(lst1,k)) }; B1==A1;
    take B2 = each (integer k; 0<=k && k<lst2_size) { RW<int>(array_shift<int>(lst2,k)) }; B2==A2;
        0<=i && i<=lst2_size; 0<=num && num<=lst1_size+i; num==evens(A1,lst1_size)+evens(A2,i);
    @*/
    {
        /*@ unfold evens(A2,i+1); @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        if (lst2[i] % 2 == 0) {
            num += 1;
        }
    }
    if (num >= lst1_size) return 1;
    return 0;
}

/*@ function [rec] (integer) leading(integer x) {
    x<10 ? x : leading(x/10)
} @*/
/*@ function (integer) selected(integer x) {
    (x>10 && rem(leading(x),2)==1 && rem(rem(x,10),2)==1) ? 1 : 0
} @*/
/*@ function [rec] (integer) selected_count(map<integer,integer> a,integer k) {
    k<=0 ? 0 : selected_count(a,k-1)+selected(a[k-1])
} @*/
int p146_specialFilter(int* nums, int nums_size)
/*@ requires 0<=nums_size && nums_size<2147483647;
    take A = each (integer k; 0<=k && k<nums_size) { RW<int>(array_shift<int>(nums,k)) };
    each (integer k; 0<=k && k<nums_size) { -2147483648<=A[k] && A[k]<=2147483647 };
    ensures return==selected_count(A,nums_size);
    take B = each (integer k; 0<=k && k<nums_size) { RW<int>(array_shift<int>(nums,k)) }; each(integer k; 0<=k && k<nums_size) { B[k]==A[k] };
@*/
{
    int num=0;
    int i;
    /*@ unfold selected_count(A,0); @*/
    for (i=0;i<nums_size;i++)
    /*@ inv {nums} unchanged; {nums_size} unchanged;
        take B = each (integer k; 0<=k && k<nums_size) { RW<int>(array_shift<int>(nums,k)) }; B==A;
        0<=i && i<=nums_size && 0<=num && num<=i && num==selected_count(A,i);
    @*/
    {
        /*@ unfold selected_count(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        if (nums[i]>10) {
            int first;
            int last;
            first = nums[i];
            last = nums[i] % 10;
            while (first >= 10)
    /*@ inv {nums} unchanged; {nums_size} unchanged;
        take B = each (integer k; 0<=k && k<nums_size) { RW<int>(array_shift<int>(nums,k)) }; B==A;
        A[i]>10 && 0<=first && first<=A[i] && leading(first)==leading(A[i]) && last==rem(A[i],10) && i<nums_size && 0<=i && i<=nums_size && 0<=num && num<=i && num==selected_count(A,i) && selected_count(A,i+1)==num+selected(A[i]);
    @*/
    {
        /*@ unfold leading(first); @*/
                first /= 10;
            }
            /*@ unfold leading(first); @*/
            if (first % 2 == 1 && last % 2 == 1) {
                num+=1;
            }
        }
    }
    return num;
}

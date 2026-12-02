/*@ function [rec] (integer) suffix_min(map<integer,integer> a,integer k) {
    k<=1 ? a[0] : (suffix_min(a,k-1)<0 ? suffix_min(a,k-1)+a[k-1] : a[k-1])
} @*/
/*@ function [rec] (integer) least_sum(map<integer,integer> a,integer k) {
    k<=1 ? a[0] : (least_sum(a,k-1)<suffix_min(a,k) ? least_sum(a,k-1) : suffix_min(a,k))
} @*/
long long p114_minSubArraySum(long long* nums, int nums_size)
/*@ requires 1<=nums_size && nums_size<2147483647;
    take A = each (integer k; 0<=k && k<nums_size) { RW<long long>(array_shift<long long>(nums,k)) };
    each (integer k; 0<=k && k<nums_size) { -9223372036854775808<=A[k] && A[k]<=9223372036854775807 };
    each (integer k; 1<=k && k<nums_size) { -9223372036854775808<=suffix_min(A,k)+A[k] && suffix_min(A,k)+A[k]<=9223372036854775807 };
    each (integer k; 1<=k && k<=nums_size) { -9223372036854775808<=suffix_min(A,k) && suffix_min(A,k)<=9223372036854775807 };
    each (integer k; 1<=k && k<=nums_size) { -9223372036854775808<=least_sum(A,k) && least_sum(A,k)<=9223372036854775807 };
    ensures return==least_sum(A,nums_size);
    take B = each (integer k; 0<=k && k<nums_size) { RW<long long>(array_shift<long long>(nums,k)) }; each(integer k; 0<=k && k<nums_size) { B[k]==A[k] };
@*/
{
    long long current,min;
    /*@ focus RW<long long>, 0; @*/
    /*@ instantiate 0; @*/
    /*@ unfold suffix_min(A,1); @*/
    /*@ unfold least_sum(A,1); @*/
    current=nums[0];
    min=nums[0];
    for (int i=1;i<nums_size;i++)
    /*@ inv {nums} unchanged; {nums_size} unchanged;
        take B = each (integer k; 0<=k && k<nums_size) { RW<long long>(array_shift<long long>(nums,k)) }; B==A;
        1<=i && i<=nums_size && current==suffix_min(A,i) && min==least_sum(A,i);
    @*/
    {
        /*@ unfold suffix_min(A,i+1); @*/
        /*@ unfold least_sum(A,i+1); @*/
        /*@ focus RW<long long>, i; @*/
        /*@ instantiate i; @*/
       if (current<0) current=current+nums[i];
       else current=nums[i];
       if (current<min) min=current;
    }
    return min;
}

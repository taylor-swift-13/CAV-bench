/*@ logic integer suffix_min{L}(long long * a,integer k) =
    k<=1 ? a[0] : (suffix_min(a,k-1)<0 ? suffix_min(a,k-1)+a[k-1] : a[k-1]); */
/*@ logic integer least_sum{L}(long long * a,integer k) =
    k<=1 ? a[0] : (least_sum(a,k-1)<suffix_min(a,k) ? least_sum(a,k-1) : suffix_min(a,k)); */
/*@ requires 1<=nums_size<2147483647;
    requires \valid(nums+(0..nums_size-1)) && \initialized(nums+(0..nums_size-1));
    requires \forall integer k; 1<=k<nums_size ==> -9223372036854775808<=suffix_min(nums,k)+nums[k]<=9223372036854775807;
    requires \forall integer k; 1<=k<=nums_size ==> -9223372036854775808<=suffix_min(nums,k)<=9223372036854775807;
    requires \forall integer k; 1<=k<=nums_size ==> -9223372036854775808<=least_sum(nums,k)<=9223372036854775807;
    assigns \nothing; ensures \result==least_sum(nums,nums_size);
*/
long long p114_minSubArraySum(long long* nums, int nums_size)
{
    long long current,min;
    current=nums[0];
    min=nums[0];
    /*@ loop invariant 1<=i && i<=nums_size && current==suffix_min(nums,i) && min==least_sum(nums,i);
        loop assigns i,min,current; loop variant nums_size-i; */
    for (int i=1;i<nums_size;i++) {
        /*@ assert suffix_min(nums,i+1)==(current<0 ? current+nums[i] : nums[i]); */
        /*@ assert least_sum(nums,i+1)==(min<suffix_min(nums,i+1) ? min : suffix_min(nums,i+1)); */
       if (current<0) current=current+nums[i];
       else current=nums[i];
       if (current<min) min=current;
    }
    return min;
}

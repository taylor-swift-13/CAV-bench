/*@ logic integer leading(integer x) =
    x<10 ? x : leading(x/10); */
/*@ logic integer selected(integer x) =
    (x>10 && leading(x)%2==1 && (x%10)%2==1) ? 1 : 0; */
/*@ logic integer selected_count{L}(int * a,integer k) =
    k<=0 ? 0 : selected_count(a,k-1)+selected(a[k-1]); */
/*@ requires 0<=nums_size<2147483647;
    requires \valid(nums+(0..nums_size-1)) && \initialized(nums+(0..nums_size-1));
    assigns \nothing; ensures \result==selected_count(nums,nums_size);
*/
int p146_specialFilter(int* nums, int nums_size)
{
    int num=0;
    int i;
    /*@ loop invariant 0<=i && i<=nums_size && 0<=num && num<=i && num==selected_count(nums,i);
        loop assigns i,num; loop variant nums_size-i; */
    for (i=0;i<nums_size;i++) {
        /*@ assert selected_count(nums,i+1)==num+selected(nums[i]); */
        if (nums[i]>10) {
            int first;
            int last;
            first = nums[i];
            last = nums[i] % 10;
            /*@ loop invariant nums[i]>10 && 0<=first && first<=nums[i] && leading(first)==leading(nums[i]) && last==nums[i]%10;
        loop assigns first; loop variant first; */
    while (first >= 10) {
        /*@ assert leading(first)==leading(first/10); */
                first /= 10;
            }
            if (first % 2 == 1 && last % 2 == 1) {
                num+=1;
            }
        }
    }
    return num;
}

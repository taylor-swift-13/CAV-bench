/*@ requires 0<=numbers_size && numbers_size<2147483647 && out_size==numbers_size;
    requires \valid(numbers+(0..numbers_size-1)) && \initialized(numbers+(0..numbers_size-1));
    requires \valid(out+(0..numbers_size-1)) && \separated(numbers+(0..numbers_size-1),out+(0..numbers_size-1));
    assigns out[0..numbers_size-1];
    ensures \initialized(out+(0..numbers_size-1));
    ensures \result==out;
    ensures \forall integer k; 0<=k<numbers_size ==>
        (\forall integer j; 0<=j<=k ==> numbers[j]<=out[k]) &&
        (\exists integer j; 0<=j<=k && numbers[j]==out[k]);
*/
int *p009_rolling_max(int *numbers, int numbers_size, int *out, int out_size)
{
    int i;
    int max = -2147483648;
    /*@ loop invariant 0<=i<=numbers_size && \initialized(out+(0..i-1));
        loop invariant i==0 ? max==(-2147483647-1) : max==out[i-1];
        loop invariant \forall integer k; 0<=k<i ==>
            (\forall integer j; 0<=j<=k ==> numbers[j]<=out[k]) &&
            (\exists integer j; 0<=j<=k && numbers[j]==out[k]);
        loop assigns i,max,out[0..numbers_size-1]; loop variant numbers_size-i; */
    for (i = 0; i < numbers_size; ++i) {
        if (numbers[i] > max) max = numbers[i];
        out[i] = max;
    }
    return out;
}

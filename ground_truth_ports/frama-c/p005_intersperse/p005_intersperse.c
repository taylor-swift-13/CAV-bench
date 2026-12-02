/*@ requires 0<=numbers_size && 2*numbers_size-1<=2147483647;
    requires \valid(numbers+(0..numbers_size-1)) && \initialized(numbers+(0..numbers_size-1));
    requires \valid(out+(0..2*numbers_size-2)) && \separated(numbers+(0..numbers_size-1),out+(0..2*numbers_size-2));
    assigns out[0..2*numbers_size-2];
    ensures \forall integer j; 0<=j<2*numbers_size-1 ==>
            out[j]==(j%2==0 ? numbers[j/2] : delimeter);
    ensures \initialized(out+(0..2*numbers_size-2));
*/
void p005_intersperse(const int *numbers, int numbers_size, int delimeter,
         int *out)
{
    int k = 0;
    if (numbers_size == 0) {
        return;
    }
    out[k] = numbers[0];
    k = k + 1;
    int i;
    /*@ loop invariant 1<=i<=numbers_size && k==2*i-1;
        loop invariant \initialized(out+(0..k-1));
        loop invariant \forall integer j; 0<=j<k ==> out[j]==(j%2==0 ? numbers[j/2] : delimeter);
        loop assigns i,k,out[0..2*numbers_size-2]; loop variant numbers_size-i; */
    for (i = 1; i < numbers_size; i++) {
        out[k] = delimeter;
        k = k + 1;
        out[k] = numbers[i];
        k = k + 1;
    }
}

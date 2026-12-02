/*@ function [rec] (integer) sum_to(map<integer,integer> a, integer k) {
    k <= 0 ? 0 : sum_to(a,k-1)+a[k-1]
}
function [rec] (integer) product_to(map<integer,integer> a, integer k) {
    k <= 0 ? 1 : product_to(a,k-1)*a[k-1]
} @*/
int *malloc_int_array(int size);
/*@ spec malloc_int_array(integer size);
    requires 0 <= size && size < 2147483647;
    ensures !is_null(return); take U = each (integer k; 0 <= k && k < size) { W<int>(array_shift<int>(return, k)) };
@*/

int *p008_sum_product(int *numbers, int numbers_size)
/*@ requires 0 <= numbers_size && numbers_size < 2147483647;
    take A = each (integer k; 0<=k && k<numbers_size) { RW<int>(array_shift<int>(numbers,k)) };
    each (integer k; 0<=k && k<numbers_size) { -2147483648 <= A[k] && A[k] <= 2147483647 };
    each (integer k; 0<=k && k<=numbers_size) {
        -2147483648 <= sum_to(A,k) && sum_to(A,k) <= 2147483647 &&
        -2147483648 <= product_to(A,k) && product_to(A,k) <= 2147483647 };
    ensures !is_null(return);
    take B = each (integer k; 0<=k && k<numbers_size) { RW<int>(array_shift<int>(numbers,k)) };
    each (integer k; 0<=k && k<numbers_size) { B[k]==A[k] };
    take O0 = RW<int>(array_shift<int>(return,0)); take O1 = RW<int>(array_shift<int>(return,1));
    O0 == sum_to(A,numbers_size); O1 == product_to(A,numbers_size);
@*/
{
    int sum = 0;
    int product = 1;
    int i;
    int *out = malloc_int_array(2);
    /*@ unfold sum_to(A,0); @*/
    /*@ unfold product_to(A,0); @*/
    for (i = 0; i < numbers_size; i++)
    /*@ inv {numbers} unchanged; {numbers_size} unchanged; 0 <= i && i <= numbers_size;
        take B = each (integer k; 0<=k && k<numbers_size) { RW<int>(array_shift<int>(numbers,k)) }; B == A;
        !is_null(out); take U = each (integer k; 0<=k && k<2) { W<int>(array_shift<int>(out,k)) };
        sum == sum_to(A,i); product == product_to(A,i);
    @*/
    {
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        /*@ unfold sum_to(A,i+1); @*/
        /*@ unfold product_to(A,i+1); @*/
        /*@ instantiate i+1; @*/
        sum += numbers[i];
        product *= numbers[i];
    }

    /*@ focus W<int>, 0; @*/
    out[0] = sum;
    /*@ focus W<int>, 1; @*/
    out[1] = product;
    return out;
}

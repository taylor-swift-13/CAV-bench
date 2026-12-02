/*@ function [rec] (integer) maximum(map<integer,integer> a,integer k) {
    k<=0 ? -2147483648 : (a[k-1]>maximum(a,k-1) ? a[k-1] : maximum(a,k-1))
} @*/
int *p009_rolling_max(int *numbers, int numbers_size, int *out, int out_size)
/*@ requires 0<=numbers_size && numbers_size<2147483647 && out_size==numbers_size;
    take A = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(numbers,j)) };
    take Unwritten = each (integer j; 0<=j && j<numbers_size) { W<int>(array_shift<int>(out,j)) };
    each (integer j; 0<=j && j<numbers_size) { -2147483648<=A[j] && A[j]<=2147483647 };
    ensures take B = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(numbers,j)) }; each (integer j; 0<=j && j<numbers_size) { B[j]==A[j] };
    take O = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(out,j)) };
    return==out; each (integer j; 0<=j && j<numbers_size) { O[j]==maximum(A,j+1) };
@*/
{
    int i;
    int max = -2147483648;
    /*@ unfold maximum(A,0); @*/
    for (i = 0; i < numbers_size; ++i)
    /*@ inv {numbers} unchanged; {numbers_size} unchanged; {out} unchanged;
        take B = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(numbers,j)) }; B==A;
        take P = each (integer j; 0<=j && j<i) { RW<int>(array_shift<int>(out,j)) };
        take U = each (integer j; i<=j && j<numbers_size) { W<int>(array_shift<int>(out,j)) };
        {out_size} unchanged; 0<=i && i<=numbers_size; max==maximum(A,i);
        each (integer j; 0<=j && j<i) { P[j]==maximum(A,j+1) };
    @*/
    {
        /*@ unfold maximum(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus W<int>, i; @*/
        if (numbers[i] > max) max = numbers[i];
        out[i] = max;
        /*@ focus RW<int>, i; @*/
    }
    return out;
}

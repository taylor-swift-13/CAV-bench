void p005_intersperse(const int *numbers, int numbers_size, int delimeter,
         int *out)
/*@ requires 0<=numbers_size && 2*numbers_size-1<=2147483647;
    take A = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(numbers,j)) };
    take Unwritten = each (integer j; 0<=j && j<2*numbers_size-1) { W<int>(array_shift<int>(out,j)) };
    each (integer j; 0<=j && j<numbers_size) { -2147483648<=A[j] && A[j]<=2147483647 };
    ensures take B = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(numbers,j)) }; each (integer j; 0<=j && j<numbers_size) { B[j]==A[j] };
    take O = each (integer j; 0<=j && j<2*numbers_size-1) { RW<int>(array_shift<int>(out,j)) };
    each (integer j; 0<=j && j<2*numbers_size-1) { O[j]==(rem(j,2)==0 ? A[j/2] : delimeter) };
@*/
{
    int k = 0;
    if (numbers_size == 0) {
        return;
    }
    /*@ focus RW<int>, 0; @*/
    /*@ focus W<int>, 0; @*/
    /*@ instantiate 0; @*/
    out[k] = numbers[0];
    k = k + 1;
    int i;
    for (i = 1; i < numbers_size; i++)
    /*@ inv {numbers} unchanged; {numbers_size} unchanged; {out} unchanged;
        take B = each (integer j; 0<=j && j<numbers_size) { RW<int>(array_shift<int>(numbers,j)) }; B==A;
        take P = each (integer j; 0<=j && j<k) { RW<int>(array_shift<int>(out,j)) };
        take U = each (integer j; k<=j && j<2*numbers_size-1) { W<int>(array_shift<int>(out,j)) };
        {delimeter} unchanged; 1<=i && i<=numbers_size; k==2*i-1;
        each (integer j; 0<=j && j<k) { P[j]==(rem(j,2)==0 ? A[j/2] : delimeter) };
    @*/
    {
        /*@ focus W<int>, k; @*/
        out[k] = delimeter;
        /*@ focus RW<int>, k; @*/
        k = k + 1;
        /*@ focus W<int>, k; @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        out[k] = numbers[i];
        /*@ focus RW<int>, k; @*/
        k = k + 1;
    }
}

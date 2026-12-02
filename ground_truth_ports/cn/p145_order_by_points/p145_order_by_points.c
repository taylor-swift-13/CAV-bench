typedef struct {
    int* data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct();
/*@ spec malloc_int_array_struct();
    requires true;
    ensures !is_null(return);
        take D = W<int *>(member_shift<IntArray>(return,data));
        take N = W<int>(member_shift<IntArray>(return,size));
@*/

int *malloc_int_array(int size);
/*@ spec malloc_int_array(integer size);
    requires 0 <= size && size < 2147483647;
    ensures !is_null(return); take U = each (integer k; 0 <= k && k < size) { W<int>(array_shift<int>(return, k)) };
@*/

void free_int_array(int *array, int size);
/*@ spec free_int_array(pointer array,integer size);
    requires !is_null(array); 0<=size && size<2147483647; take A=each(integer j; 0<=j && j<size) { RW<int>(array_shift<int>(array,j)) };
    ensures true;
@*/
/*@ function (integer) magnitude(integer x) { x<0 ? -x : x }
function [rec] (integer) first_digit(integer n) {
    n<10 ? n : first_digit(n/10)
}
function [rec] (integer) high_power(integer n,integer p) {
    p<=0 || p*10>n ? p : high_power(n,p*10)
}
function [rec] (integer) tail_sum(integer n) {
    n<=0 ? 0 : rem(n,10)+tail_sum(n/10)
}
function (integer) weight(integer x) {
    let n=magnitude(x); let h=first_digit(n);
    (x>=0 ? h : -h)+(n<10 ? 0 : tail_sum(rem(n,high_power(n,1))))
}
function (boolean) exchange(integer left,integer right) { weight(left)>weight(right) }
function (map<integer,integer>) swap_at(map<integer,integer> a,integer j) {
    exchange(a[j-1],a[j]) ? a[(j-1): a[j], j: a[j-1]] : a
}
function [rec] (map<integer,integer>) pass_prefix(map<integer,integer> a,integer steps) {
    steps<=0 ? a : swap_at(pass_prefix(a,steps-1),steps)
}
function [rec] (map<integer,integer>) passes(map<integer,integer> a,integer size,integer k) {
    k<=0 ? a : pass_prefix(passes(a,size,k-1),size-1)
}
@*/
int abs(int x)
/*@ requires -2147483648<x && x<=2147483647; ensures return==(x<0 ? -x : x); @*/
{
    if (x < 0) return -x;
    else return x;
}
int signed_digit_score(int x)
/*@ requires -100000000<x && x<100000000;
    ensures -2147483648<return && return<2147483647 && return==weight(x); @*/
{
    int t = abs(x);
    int msd = 0;
    int sum = 0;
    while (t >= 10)
    /*@ inv {x} unchanged; sum==0; 0<=t && t<100000000; first_digit(t)==first_digit(magnitude(x)); @*/
    {
        /*@ unfold first_digit(t); @*/
        t /= 10;
    }
    /*@ unfold first_digit(t); @*/
    msd = t;
    sum += (x >= 0) ? msd : -msd;
    t = abs(x);
    if (t >= 10) {
        int p = 1;
        while (p * 10 <= t)
        /*@ inv {x} unchanged; t==magnitude(x) && 10<=t && t<100000000; 1<=p && p<=t;
            high_power(t,p)==high_power(t,1); msd==first_digit(t) && 0<=msd && msd<=9; sum==(x>=0 ? msd : -msd); @*/
        {
            /*@ unfold high_power(t,p); @*/
            p *= 10;
        }
        /*@ unfold high_power(t,p); @*/
        t %= p;
    } else t = 0;
    /*@ unfold tail_sum(0); @*/
    while (t > 0)
    /*@ inv {x} unchanged; 0<=t && t<100000000; -9<=sum && sum+t<=100000010; sum+tail_sum(t)==weight(x); @*/
    {
        /*@ unfold tail_sum(t); @*/
        sum += t % 10;
        t /= 10;
    }
    /*@ unfold tail_sum(0); @*/
    return sum;
}
IntArray *p145_order_by_points(int* nums, int nums_size)
/*@ requires 0<=nums_size && nums_size<2147483647;
    take A=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(nums,z)) };
    each(integer z; 0<=z && z<nums_size) { -100000000<A[z] && A[z]<100000000 };
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take R=RW<int>(member_shift<IntArray>(return,size)); R==nums_size;
    let ordered=passes(A,nums_size,nums_size); take Y=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(D,z)) }; each(integer z; 0<=z && z<nums_size) { Y[z]==ordered[z] };
    take B=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(nums,z)) }; each(integer z; 0<=z && z<nums_size) { B[z]==A[z] };
@*/
{
    IntArray *out = malloc_int_array_struct();
    int* score;
    out->size = nums_size;
    out->data = malloc_int_array(nums_size);
    score = malloc_int_array(nums_size);
    int *data = out->data;
    if (data == 0 || score == 0) {
        out->size = 0;
        return out;
    }
    int i;
    for (i=0;i<nums_size;i++)
    /*@ inv {nums} unchanged; {nums_size} unchanged; !is_null(out) && !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==nums_size;
        take B=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(nums,z)) }; each(integer z; 0<=z && z<nums_size) { B[z]==A[z] };
        0<=i && i<=nums_size; !is_null(score);
        take K=each(integer z; 0<=z && z<i) { RW<int>(array_shift<int>(score,z)) }; each(integer z; 0<=z && z<i) { K[z]==weight(A[z]) };
        take T=each(integer z; i<=z && z<nums_size) { W<int>(array_shift<int>(score,z)) };
        take V=each(integer z; 0<=z && z<i) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<i) { V[z]==A[z] };
        take U=each(integer z; i<=z && z<nums_size) { W<int>(array_shift<int>(data,z)) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ focus W<int>, i; @*/
        data[i] = nums[i];
        score[i] = signed_digit_score(nums[i]);
        /*@ focus RW<int>, i; @*/
    }
    /*@ unfold passes(A,nums_size,0); @*/
    for (i=0;i<nums_size;i++)
    /*@ inv {nums} unchanged; {nums_size} unchanged; !is_null(out) && !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==nums_size;
        take B=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(nums,z)) }; each(integer z; 0<=z && z<nums_size) { B[z]==A[z] };
        !is_null(score); 0<=i && i<=nums_size;
        let state=passes(A,nums_size,i);
        take V=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<nums_size) { V[z]==state[z] };
        take K=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(score,z)) }; each(integer z; 0<=z && z<nums_size) { K[z]==weight(state[z]) };
    @*/
    {
        int j;
        /*@ unfold pass_prefix(passes(A,nums_size,i),0); @*/
        for (j=1;j<nums_size;j++)
        /*@ inv {nums} unchanged; {nums_size} unchanged; !is_null(out) && !is_null(data);
            take D=RW<int *>(member_shift<IntArray>(out,data)); D==data; take R=RW<int>(member_shift<IntArray>(out,size)); R==nums_size;
            take B=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(nums,z)) }; each(integer z; 0<=z && z<nums_size) { B[z]==A[z] };
            !is_null(score); 0<=i && i<nums_size; 1<=j && j<=nums_size;
            let state=pass_prefix(passes(A,nums_size,i),j-1);
            take V=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(data,z)) }; each(integer z; 0<=z && z<nums_size) { V[z]==state[z] };
            take K=each(integer z; 0<=z && z<nums_size) { RW<int>(array_shift<int>(score,z)) }; each(integer z; 0<=z && z<nums_size) { K[z]==weight(state[z]) };
        @*/
        {
            /*@ instantiate j; @*/
            /*@ instantiate j-1; @*/
            /*@ focus RW<int>, j; @*/
            /*@ focus RW<int>, j-1; @*/
            /*@ unfold pass_prefix(passes(A,nums_size,i),j); @*/
            if (score[j-1]>score[j])
            {
                int m=score[j];score[j]=score[j-1];score[j-1]=m;
                m=data[j];data[j]=data[j-1];data[j-1]=m;
                /*@ focus RW<int>, j; @*/
                /*@ focus RW<int>, j-1; @*/
            }
        }
        /*@ unfold passes(A,nums_size,i+1); @*/
    }
    free_int_array(score, nums_size);
    return out;
}

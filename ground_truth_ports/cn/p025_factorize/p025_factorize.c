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

/*@ datatype Factors { EmptyFactors {}, AppendFactor { datatype Factors prefix, integer value } }
function [rec] (datatype Factors) trial(integer n,integer i,datatype Factors prefix) {
    n<2 || i<2 || i>n/i ? AppendFactor{prefix:prefix,value:n} :
    (rem(n,i)==0 ? trial(n/i,i,AppendFactor{prefix:prefix,value:i}) : trial(n,i+1,prefix))
}
predicate [rec] (datatype Factors) FactorPrefix(pointer p,integer size) {
    if (size<=0) { return EmptyFactors{}; }
    else {
        take prev=FactorPrefix(p,size-1);
        take value=RW<int>(array_shift<int>(p,size-1));
        return AppendFactor{prefix:prev,value:value};
    }
} @*/
IntArray *p025_factorize(int n)
/*@ requires 2<=n && n<2147483647; let orig=n;
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data));
    take N=RW<int>(member_shift<IntArray>(return,size)); 0<=N && N<=orig;
    take actual=FactorPrefix(D,N); actual==trial(orig,2,EmptyFactors{});
    take U=each(integer j; N<=j && j<orig) { W<int>(array_shift<int>(D,j)) };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->size = 0;
    out->data = malloc_int_array(n);
    int *data = out->data;
    /*@ unfold trial(orig,2,EmptyFactors{}); @*/
    /*@ focus W<int>, 0; @*/
    for (int i=2;i<=n/i;i++)
    /*@ inv 2<=n && n<=orig; 2<=i && i<=46341; !is_null(out); !is_null(data);
        take D=RW<int *>(member_shift<IntArray>(out,data)); D==data;
        take N=RW<int>(member_shift<IntArray>(out,size)); 0<=N && N+n<=orig;
        take prefix=FactorPrefix(data,N); trial(n,i,prefix)==trial(orig,2,EmptyFactors{});
        i<=n/i || AppendFactor{prefix:prefix,value:n}==trial(orig,2,EmptyFactors{});
        take next=W<int>(array_shift<int>(data,N));
        take U=each(integer j; N+1<=j && j<orig) { W<int>(array_shift<int>(data,j)) };
    @*/
    {
        /*@ unfold trial(n,i,prefix); @*/
        /*@ unfold trial(n,i+1,prefix); @*/
        /*@ unfold trial(n/i,i,AppendFactor{prefix:prefix,value:i}); @*/
        if (n%i==0)
        {
            n=n/i;
            /*@ focus W<int>, N; @*/
            data[out->size] = i;
            out->size = out->size + 1;
            /*@ focus W<int>, N+1; @*/
            i-=1;
        }
    }

    data[out->size] = n;
    out->size = out->size + 1;
    return out;
}

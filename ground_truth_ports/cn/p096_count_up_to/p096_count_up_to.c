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

/*@ function [rec] (boolean) prime_suffix(integer v,map<integer,integer> primes,integer j,integer size) {
    j>=size || primes[j]<=0 || primes[j]>v/primes[j] ? true :
    rem(v,primes[j])!=0 && prime_suffix(v,primes,j+1,size)
}
@*/
IntArray *p096_count_up_to(int n)
/*@ requires cn_ghost map<integer,integer> primes,map<integer,integer> count;
    0<=n && n<2147483647; count[0]==0 && count[1]==0 && count[2]==0;
    each(integer v; 2<=v && v<=n) { 0<=count[v] && count[v]<v && (v==2 || count[v]>0) };
    each(integer v; 2<=v && v<n) {
    let ok=prime_suffix(v,primes,0,count[v]);
    count[v+1]==count[v]+(ok ? 1 : 0) && (!ok || primes[count[v]]==v) };
    ensures !is_null(return); take D=RW<int *>(member_shift<IntArray>(return,data));
    take N=RW<int>(member_shift<IntArray>(return,size)); N==count[n] && 0<=N && N<=n;
    take Values=each(integer r; 0<=r && r<N) { RW<int>(array_shift<int>(D,r)) };
    each(integer r; 0<=r && r<N) { Values[r]==primes[r] && 2<=Values[r] && Values[r]<n };
    take U=each(integer r; N<=r && r<n) { W<int>(array_shift<int>(D,r)) };
@*/
{
    IntArray *out = malloc_int_array_struct();
    out->data = malloc_int_array(n);
    int *data = out->data;
    int output_size = 0;
    out->size = 0;
    int i;
    if (n > 2) {
        for (i=2;i<n;i++)
        /*@ inv {n} unchanged; !is_null(out) && !is_null(data); 2<n; 2<=i && i<=n;
            0<=output_size && output_size<i && output_size==count[i];
            take D=RW<int *>(member_shift<IntArray>(out,data)); D==data;
            take N=RW<int>(member_shift<IntArray>(out,size)); N==0;
            take Values=each(integer r; 0<=r && r<output_size) { RW<int>(array_shift<int>(data,r)) };
            each(integer r; 0<=r && r<output_size) { Values[r]==primes[r] && 2<=Values[r] && Values[r]<n };
            take U=each(integer r; output_size<=r && r<n) { W<int>(array_shift<int>(data,r)) };

        @*/
        {
            /*@ instantiate i; @*/
            /*@ instantiate i+1; @*/
            if (output_size == 0) {
                /*@ unfold prime_suffix(i,primes,0,output_size); @*/
                /*@ focus W<int>, output_size; @*/
                data[output_size] = i;
                /*@ focus RW<int>, output_size; @*/
                output_size = output_size + 1;
            } else {
                int j;
                int isp=1;
                /*@ focus RW<int>, 0; @*/
                /*@ instantiate 0; @*/
                for (j=0;j<output_size && data[j] <= i/data[j];j++)
                /*@ inv {n} unchanged; !is_null(out) && !is_null(data); 2<n; 2<=i && i<=n;
                    0<=output_size && output_size<i && output_size==count[i];
                    take D=RW<int *>(member_shift<IntArray>(out,data)); D==data;
                    take N=RW<int>(member_shift<IntArray>(out,size)); N==0;
                    0<output_size && 0<=j && j<=output_size; let idx=(j<output_size ? j : output_size-1);
                    take V=each(integer r; 0<=r && r<idx) { RW<int>(array_shift<int>(data,r)) };
                    each(integer r; 0<=r && r<idx) { V[r]==primes[r] && 2<=V[r] && V[r]<n };
                    take cur=RW<int>(array_shift<int>(data,idx)); cur==primes[idx] && 2<=cur && cur<n;
                    take H=each(integer r; idx<r && r<output_size) { RW<int>(array_shift<int>(data,r)) };
                    each(integer r; idx<r && r<output_size) { H[r]==primes[r] && 2<=H[r] && H[r]<n };
                    take U=each(integer r; output_size<=r && r<n) { W<int>(array_shift<int>(data,r)) };
                    i<n && 0<=j && j<=output_size && (isp==1 || isp==0); (isp==1 && prime_suffix(i,primes,j,output_size))==prime_suffix(i,primes,0,output_size);
                @*/
                {
                    /*@ instantiate j; @*/
                    /*@ focus RW<int>, j; @*/
                    /*@ unfold prime_suffix(i,primes,j,output_size); @*/
                    if (i%data[j]==0) isp=0;
                    /*@ split_case j+1<output_size; @*/
                    /*@ instantiate j+1; @*/
                    /*@ focus RW<int>, j+1; @*/
                    /*@ focus RW<int>, j; @*/
                }
                /*@ unfold prime_suffix(i,primes,j,output_size); @*/
                /*@ focus RW<int>, (j<output_size ? j : output_size-1); @*/
                /*@ instantiate i; @*/
                if (isp) {
                    /*@ focus W<int>, output_size; @*/
                    data[output_size] = i;
                    /*@ focus RW<int>, output_size; @*/
                    output_size = output_size + 1;
                }
            }
        }
    }
    /*@ instantiate n; @*/
    out->size = output_size;
    return out;
}

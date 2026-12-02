char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n > 0;
    ensures !is_null(return);
        take U = each (integer k; 0 <= k && k < n) {W<char>(array_shift<char>(return,k))};
@*/
/*@ function (integer) width(integer v) { v<=0 ? 0 : (v<10 ? 1 : (v<100 ? 2 : (v<1000 ? 3 : (v<10000 ? 4 : (v<100000 ? 5 : (v<1000000 ? 6 : (v<10000000 ? 7 : (v<100000000 ? 8 : (v<1000000000 ? 9 : 10))))))))) }
function (integer) endpos(integer v) { 1+2*v+(v>=10 ? v-10+1 : 0)+(v>=100 ? v-100+1 : 0)+(v>=1000 ? v-1000+1 : 0)+(v>=10000 ? v-10000+1 : 0)+(v>=100000 ? v-100000+1 : 0)+(v>=1000000 ? v-1000000+1 : 0)+(v>=10000000 ? v-10000000+1 : 0)+(v>=100000000 ? v-100000000+1 : 0)+(v>=1000000000 ? v-1000000000+1 : 0) }
predicate [rec] (integer) Digits(pointer p,integer count,integer prefix) {
    if (count<=0) { return prefix; }
    else {
        take c=RW<char>(p); assert(48<=c && c<=57);
        take value=Digits(array_shift<char>(p,1),count-1,prefix*10+c-48);
        return value;
    }
}
predicate [rec] (boolean) Sequence(pointer p,integer n) {
    if (n<=0) { take zero=RW<char>(p); assert(zero==48); return true; }
    else {
        take before=Sequence(p,n-1);
        take space=RW<char>(array_shift<char>(p,endpos(n-1))); assert(space==32);
        take value=Digits(array_shift<char>(p,endpos(n-1)+1),width(n),0);
        assert(value==n); return true;
    }
} @*/
char* p015_string_sequence(int n)
/*@ requires 0<=n && 12*(n+1)+1<2147483647; let capacity=12*(n+1)+1;
    endpos(n)+1<=capacity;
    ensures take result=Sequence(return,n);
    take nul=RW<char>(array_shift<char>(return,endpos(n))); nul==0;
    take U=each(integer z; endpos(n)+1<=z && z<capacity) { W<char>(array_shift<char>(return,z)) };
@*/
{
    int cap = 12 * (n + 1) + 1;
    char *out = malloc_char_array(cap);
    int k = 0;
    int i = 1;
    /*@ focus W<char>, 0; @*/
    out[0] = 48;
    k = 1;
    {
    int t = 0;
    int digits = 0;
    int j = 0;
    int fill = 0;
    for (i = 1; i <= n; i++)
    /*@ inv {n} unchanged; cap==capacity; !is_null(out); 1<=i && i<=n+1;
        k==endpos(i-1); take S=Sequence(out,i-1);
        take U=each(integer z; k<=z && z<cap) { W<char>(array_shift<char>(out,z)) };
    @*/
    {
        t = i;
        digits = 0;
        while (t > 0)
        /*@ inv {n} unchanged; cap==capacity; !is_null(out);
        1<=i && i<=n;
        take S=Sequence(out,i-1);
        k==endpos(i-1); 0<=t && t<=i; digits>=0 && digits+width(t)==width(i);
        take U=each(integer z; k<=z && z<cap) { W<char>(array_shift<char>(out,z)) };
    @*/
        {
            digits = digits + 1;
            t = t / 10;
        }
        /*@ focus W<char>, k; @*/
        out[k] = 32;
        k = k + 1;
        for (j = 0; j < digits; j++)
        /*@ inv {n} unchanged; cap==capacity; !is_null(out);
        1<=i && i<=n;
        take S=Sequence(out,i-1);
        k==endpos(i-1)+1; digits==width(i);
        take sep=RW<char>(array_shift<char>(out,k-1)); sep==32;
        0<=j && j<=digits;
        take P=each(integer z; k<=z && z<k+j) { RW<char>(array_shift<char>(out,z)) };
        take U=each(integer z; k+j<=z && z<cap) { W<char>(array_shift<char>(out,z)) };
    @*/
        {
            /*@ focus W<char>, k+j; @*/
            out[k + j] = 0;
            /*@ focus RW<char>, k+j; @*/
        }
        t = i;
        fill = digits;
        while (t > 0)
        /*@ inv {n} unchanged; cap==capacity; !is_null(out);
        1<=i && i<=n;
        take S=Sequence(out,i-1);
        k==endpos(i-1)+1; digits==width(i);
        take sep=RW<char>(array_shift<char>(out,k-1)); sep==32;
        0<=t && t<=i; fill==width(t); 0<=fill && fill<=digits;
        take P=each(integer z; k<=z && z<k+fill) { RW<char>(array_shift<char>(out,z)) };
        take V=Digits(array_shift<char>(out,k+fill),digits-fill,t); V==i;
        take U=each(integer z; k+digits<=z && z<cap) { W<char>(array_shift<char>(out,z)) };
    @*/
        {
            /*@ focus RW<char>, k+fill-1; @*/
            /*@ assert (t==10*(t/10)+rem(t,10)); @*/
            fill = fill - 1;
            out[k + fill] = 48 + (t % 10);
            t = t / 10;
        }
        k = k + digits;
    }
    }
    /*@ focus W<char>, k; @*/
    out[k] = 0;
    return out;
}

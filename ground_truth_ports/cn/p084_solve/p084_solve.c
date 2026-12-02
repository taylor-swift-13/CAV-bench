char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires 0<n;
    ensures !is_null(return); take U = each (integer k; (0)<=k && k<(n)) { W<char>(array_shift<char>(return,k)) };
@*/
/*@ function (integer) width(integer v) {
    (v<32768 ? (v<128 ? (v<8 ? (v<2 ? (v<1 ? 0 : 1) : (v<4 ? 2 : 3)) : (v<32 ? (v<16 ? 4 : 5) : (v<64 ? 6 : 7))) : (v<2048 ? (v<512 ? (v<256 ? 8 : 9) : (v<1024 ? 10 : 11)) : (v<8192 ? (v<4096 ? 12 : 13) : (v<16384 ? 14 : 15)))) : (v<8388608 ? (v<524288 ? (v<131072 ? (v<65536 ? 16 : 17) : (v<262144 ? 18 : 19)) : (v<2097152 ? (v<1048576 ? 20 : 21) : (v<4194304 ? 22 : 23))) : (v<134217728 ? (v<33554432 ? (v<16777216 ? 24 : 25) : (v<67108864 ? 26 : 27)) : (v<536870912 ? (v<268435456 ? 28 : 29) : (v<1073741824 ? 30 : 31)))))
} @*/
/*@ function [rec] (integer) drop_bits(integer v,integer k) {
    k<=0 ? v : drop_bits(v,k-1)/2
} @*/
/*@ function (integer) bit_at(integer v,integer width_,integer i) {
    48+rem(drop_bits(v,width_-1-i),2)
} @*/
/*@ function [rec] (integer) digit_sum(integer v) {
    v<=0 ? 0 : rem(v,10)+digit_sum(v/10)
} @*/
/*@ predicate (boolean) OutputText(pointer p,integer v,integer len,boolean literal) {
    if (literal) {
        take C0 = RW<char>(array_shift<char>(p,0)); assert(C0==48);
        take C1 = RW<char>(array_shift<char>(p,1)); assert(C1==0);
        return true;
    } else {
        take R = each (integer k; (0)<=k && k<(len+1)) { RW<char>(array_shift<char>(p,k)) };
        assert(each (integer k; 0<=k && k<=len) { R[k]==(k==len ? 0 : bit_at(v,len,k)) });
        return true;
    }
} @*/
char* p084_solve(int N)
/*@ requires 0<=N && N<=10000; let v=digit_sum(N); let len=v==0 ? 1 : width(v); let literal=v==0;
    ensures !is_null(return); take R = OutputText(return,v,len,literal);
@*/
{
    /*@ unfold digit_sum(0); @*/
    if (N == 0) {
        char *out_zero = malloc_char_array(2);
        /*@ focus W<char>, 0; @*/
        out_zero[0] = 48;
        /*@ focus W<char>, 1; @*/
        out_zero[1] = 0;
        return out_zero;
    } else {
        int origN = N;
        int x = N;
        int sum = 0;
        int num = 0;
        int orig = 0;
        int bits = 0;
        int t = 0;
        int total = 0;
        int i = 0;
        char *out = 0;
        while (x > 0)
        /*@ inv {N} unchanged; bits==0; 0<=x && 0<=sum && sum+x<=N && sum+digit_sum(x)==v; @*/
        {
            /*@ unfold digit_sum(x); @*/
            sum = sum + (x % 10);
            x = x / 10;
        }
        /*@ unfold digit_sum(0); @*/
        if (sum == 0) {
            char *out_zero = malloc_char_array(2);
            /*@ focus W<char>, 0; @*/
            out_zero[0] = 48;
            /*@ focus W<char>, 1; @*/
            out_zero[1] = 0;
            return out_zero;
        }
        num = sum;
        orig = num;
        t = num;
        while (t > 0)
        /*@ inv !literal && v>0 && v<2147483646 && orig==v && len==width(v) && num==v && t>=0 && bits>=0 && bits+t<=v && bits+width(t)==width(v); @*/
        {
            bits = bits + 1;
            t = t / 2;
        }
        total = bits;
        out = malloc_char_array(total + 1);
        for (i = 0; i <= total; i++)
        /*@ inv !literal && v>0 && v<2147483646 && orig==v && len==width(v) && 0<total && total==width(v) && total<=v && !is_null(out) && bits==total && num==v && 0<=i && i<=total+1;
            take P = each (integer k; (0)<=k && k<(i)) { RW<char>(array_shift<char>(out,k)) }; take U = each (integer k; (i)<=k && k<(total+1)) { W<char>(array_shift<char>(out,k)) }; i<=total || P[total]==0;
        @*/
        {
            /*@ focus W<char>, i; @*/
            /*@ split_case (i==total); @*/
            out[i] = 0;
            /*@ focus RW<char>, i; @*/
        }
        /*@ unfold drop_bits(v,0); @*/
        while (num > 0)
        /*@ inv !literal && v>0 && v<2147483646 && orig==v && len==width(v) && 0<total && total==width(v) && total<=v && !is_null(out) && 0<=bits && bits<=total && 0<=num && bits==width(num) && num==drop_bits(v,total-bits);
            take P = each (integer k; (0)<=k && k<(total+1)) { RW<char>(array_shift<char>(out,k)) }; P[total]==0;
            each (integer k; bits+0<=k && k<total+0) { P[k]==bit_at(v,total,k-0) };
        @*/
        {
            /*@ unfold drop_bits(v,total-bits+1); @*/
            /*@ focus RW<char>, bits-1+0; @*/
            bits = bits - 1;
            out[bits] = 48 + (num % 2);
            /*@ focus RW<char>, total; @*/
            num = num / 2;
        }
        return out;
    }
}

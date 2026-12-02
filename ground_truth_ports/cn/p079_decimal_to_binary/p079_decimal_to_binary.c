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
/*@ predicate (boolean) OutputText(pointer p,integer v,integer len,boolean literal) {
    if (literal) {
        take C0 = RW<char>(array_shift<char>(p,0)); assert(C0==100);
        take C1 = RW<char>(array_shift<char>(p,1)); assert(C1==98);
        take C2 = RW<char>(array_shift<char>(p,2)); assert(C2==48);
        take C3 = RW<char>(array_shift<char>(p,3)); assert(C3==100);
        take C4 = RW<char>(array_shift<char>(p,4)); assert(C4==98);
        take C5 = RW<char>(array_shift<char>(p,5)); assert(C5==0);
        return true;
    } else {
        take R = each (integer k; (2)<=k && k<(len-2)) { RW<char>(array_shift<char>(p,k)) };
        assert(each (integer k; 2<=k && k<len-2) { R[k]==bit_at(v,len-4,k-2) });
        take H0=RW<char>(array_shift<char>(p,0)); assert(H0==100);
        take H1=RW<char>(array_shift<char>(p,1)); assert(H1==98);
        take T0=RW<char>(array_shift<char>(p,len-2)); assert(T0==100);
        take T1=RW<char>(array_shift<char>(p,len-1)); assert(T1==98);
        take T2=RW<char>(array_shift<char>(p,len)); assert(T2==0);
        return true;
    }
} @*/
char* p079_decimal_to_binary(int decimal)
/*@ requires 0<=decimal && decimal+5<2147483647; let v=decimal; let len=(v==0 ? 1 : width(v))+4; let literal=v==0;
    ensures !is_null(return); take R = OutputText(return,v,len,literal);
@*/
{
    if (decimal == 0) {
        char *out_zero = malloc_char_array(6);
        /*@ focus W<char>, 0; @*/
        out_zero[0] = 100;
        /*@ focus W<char>, 1; @*/
        out_zero[1] = 98;
        /*@ focus W<char>, 2; @*/
        out_zero[2] = 48;
        /*@ focus W<char>, 3; @*/
        out_zero[3] = 100;
        /*@ focus W<char>, 4; @*/
        out_zero[4] = 98;
        /*@ focus W<char>, 5; @*/
        out_zero[5] = 0;
        return out_zero;
    } else {
        int orig = decimal;
        int x = decimal;
        int bits = 0;
        int total = 0;
        int i = 0;
        int num = decimal;
        char *out = 0;
        while (x > 0)
        /*@ inv !literal && v>0 && v<2147483646 && orig==v && len==width(v)+4 && num==v && x>=0 && bits>=0 && bits+x<=v && bits+width(x)==width(v); @*/
        {
            bits = bits + 1;
            x = x / 2;
        }
        total = bits;
        out = malloc_char_array(total + 5);
        /*@ focus W<char>, 0; @*/
        out[0] = 100;
        /*@ focus W<char>, 1; @*/
        out[1] = 98;
        i = 0;
        while (i < total)
        /*@ inv !literal && v>0 && v<2147483646 && orig==v && len==width(v)+4 && 0<total && total==width(v) && total<=v && !is_null(out) && bits==total && num==v && 0<=i && i<=total;
            take H0 = RW<char>(array_shift<char>(out,0)); H0==100; take H1 = RW<char>(array_shift<char>(out,1)); H1==98; take P = each (integer k; (2)<=k && k<(i+2)) { RW<char>(array_shift<char>(out,k)) }; take U = each (integer k; (i+2)<=k && k<(total+5)) { W<char>(array_shift<char>(out,k)) };
        @*/
        {
            /*@ focus W<char>, i+2; @*/
            out[i + 2] = 0;
            /*@ focus RW<char>, i + 2; @*/
            i = i + 1;
        }
        /*@ focus W<char>, total+4; @*/
        out[total + 4] = 0;
        /*@ focus W<char>, total+3; @*/
        out[total + 3] = 98;
        /*@ focus W<char>, total+2; @*/
        out[total + 2] = 100;
        i = total + 5;
        /*@ unfold drop_bits(v,0); @*/
        while (num > 0)
        /*@ inv !literal && v>0 && v<2147483646 && orig==v && len==width(v)+4 && 0<total && total==width(v) && total<=v && !is_null(out) && 0<=bits && bits<=total && 0<=num && bits==width(num) && num==drop_bits(v,total-bits);
            take H0 = RW<char>(array_shift<char>(out,0)); H0==100; take H1 = RW<char>(array_shift<char>(out,1)); H1==98; take P = each (integer k; (2)<=k && k<(total+2)) { RW<char>(array_shift<char>(out,k)) }; take T0=RW<char>(array_shift<char>(out,total+2)); T0==100; take T1=RW<char>(array_shift<char>(out,total+3)); T1==98; take T2=RW<char>(array_shift<char>(out,total+4)); T2==0;
            each (integer k; bits+2<=k && k<total+2) { P[k]==bit_at(v,total,k-2) };
        @*/
        {
            /*@ unfold drop_bits(v,total-bits+1); @*/
            /*@ focus RW<char>, bits-1+2; @*/
            bits = bits - 1;
            out[bits + 2] = 48 + (num % 2);
            num = num / 2;
        }
        return out;
    }
}

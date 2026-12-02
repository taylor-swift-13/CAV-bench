char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n > 0;
    ensures !is_null(return);
        take U = each (integer k; 0 <= k && k < n) {W<char>(array_shift<char>(return,k))};
@*/
/*@ function [rec] (integer) digit_count(integer x,integer b) {
    x<=0 || b<2 ? 0 : 1+(digit_count(x/b,b)>0 ? digit_count(x/b,b) : 0)
}
predicate [rec] ({integer len, integer value}) BaseText(pointer p,integer b,boolean active,integer prefix) {
    if (active) {
        take ch=RW<char>(p);
        assert(ch==0 || (48<=ch && ch<48+b));
        take rest=BaseText(array_shift<char>(p,1),b,ch!=0,prefix*b+ch-48);
        return (ch==0 ? {len: 0, value: prefix} :
                {len: 1+rest.len, value: rest.value});
    } else {
        return {len: 0, value: prefix};
    }
} @*/
char* p044_change_base(int x, int base)
/*@ requires 0<=x && x<2147483647 && 2<=base && base<10; let orig=x;
    ensures take O=BaseText(return,base,true,0); 1<=O.len && O.len<2147483647 && O.value==orig;
@*/
{
    if (x == 0) {
        char *out0 = malloc_char_array(2);
        /*@ focus W<char>, 0; @*/
        out0[0] = 48;
        /*@ focus W<char>, 1; @*/
        out0[1] = 0;
        return out0;
    } else {
        int digits = 0;
        int t = x;
        int total = 0;
        char *out = 0;
        int i = 0;
        /*@ unfold digit_count(base-base,base); @*/
        while (t > 0)
        /*@ inv {base} unchanged; x==orig && 0<orig && 0<=t && 0<=digits && digits+t<=orig;
            digits+digit_count(t,base)==digit_count(orig,base);
            digits>0 || t==orig;
        @*/
        {
            /*@ unfold digit_count(t,base); @*/
            /*@ unfold digit_count(t/base,base); @*/
            digits = digits + 1;
            t = t / base;
        }
        /*@ unfold digit_count(0,base); @*/
        total = digits;
        out = malloc_char_array(total + 1);
        for (i = 0; i <= total; i++)
        /*@ inv {base} unchanged; 0<orig && 0<total && total<=orig && total==digit_count(orig,base); !is_null(out); x==orig && digits==total && 0<=i && i<=total+1;
            take P=each(integer k; 0<=k && k<i) { RW<char>(array_shift<char>(out,k)) }; take U=each(integer k; i<=k && k<total+1) { W<char>(array_shift<char>(out,k)) }; i<=total || P[total]==0;
        @*/
        {
            /*@ focus W<char>, i; @*/
            /*@ split_case i==total; @*/
            out[i] = 0;
            /*@ focus RW<char>, i; @*/
        }
        /*@ focus RW<char>, total; @*/
        while (x > 0)
        /*@ inv {base} unchanged; 0<orig && 0<total && total<=orig && total==digit_count(orig,base); !is_null(out); 0<=x && 0<=digits && digits<=total && digits==digit_count(x,base);
            take P=each(integer k; 0<=k && k<digits) { RW<char>(array_shift<char>(out,k)) };
            take S=BaseText(array_shift<char>(out,digits),base,true,x); S.len==total-digits && orig==S.value;
        @*/
        {
            /*@ unfold digit_count(x,base); @*/
            /*@ unfold digit_count(x/base,base); @*/
            /*@ focus RW<char>, digits-1; @*/
            digits = digits - 1;
            out[digits] = 48 + (x % base);
            /*@ assert (x==x/base*base+rem(x,base)); @*/
            x = x / base;
        }
        /*@ unfold digit_count(0,base); @*/
        return out;
    }
}

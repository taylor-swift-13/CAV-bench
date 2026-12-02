char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n > 0;
    ensures !is_null(return);
        take U = each (integer k; 0 <= k && k < n) {W<char>(array_shift<char>(return,k))};
@*/
/*@ function (integer) roman_width(integer d) {
    d<=3 ? d : (d==4 || d==9 ? 2 : d-4)
}
function (integer) roman_char(integer one,integer ten,integer five,integer d,integer j) {
    d==4 ? (j==0 ? one : five) : (d==9 ? (j==0 ? one : ten) : (d>=5 && j==0 ? five : one))
} @*/
int append_roman_digit(char *out, int pos, int one, int ten, int five, int digit)
/*@ requires cn_ghost integer cap; 0<=pos && pos+4<cap && cap<=2147483647;
    0<=digit && digit<=9 && 0<=one && one<=127 && 0<=ten && ten<=127 && 0<=five && five<=127;
    take P=each(integer j; 0<=j && j<pos) { RW<char>(array_shift<char>(out,j)) };
    take U=each(integer j; pos<=j && j<cap) { W<char>(array_shift<char>(out,j)) };
    ensures return==pos+roman_width(digit) && pos<=return && return<cap;
    take B=each(integer j; 0<=j && j<return) { RW<char>(array_shift<char>(out,j)) };
    each(integer j; 0<=j && j<pos) { B[j]==P[j] };
    each(integer j; pos<=j && j<return) { B[j]==roman_char(one,ten,five,digit,j-pos) };
    take Spare=each(integer j; return<=j && j<cap) { W<char>(array_shift<char>(out,j)) };
@*/
{
    if (digit == 0) {
        return pos;
    } else if (digit == 1) {
        /*@ focus W<char>, pos; @*/
        out[pos] = one;
        /*@ focus RW<char>, pos; @*/
        return pos + 1;
    } else if (digit == 2) {
        /*@ focus W<char>, pos; @*/
        out[pos] = one;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = one;
        /*@ focus RW<char>, pos + 1; @*/
        return pos + 2;
    } else if (digit == 3) {
        /*@ focus W<char>, pos; @*/
        out[pos] = one;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = one;
        /*@ focus RW<char>, pos + 1; @*/
        /*@ focus W<char>, pos + 2; @*/
        out[pos + 2] = one;
        /*@ focus RW<char>, pos + 2; @*/
        return pos + 3;
    } else if (digit == 4) {
        /*@ focus W<char>, pos; @*/
        out[pos] = one;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = five;
        /*@ focus RW<char>, pos + 1; @*/
        return pos + 2;
    } else if (digit == 5) {
        /*@ focus W<char>, pos; @*/
        out[pos] = five;
        /*@ focus RW<char>, pos; @*/
        return pos + 1;
    } else if (digit == 6) {
        /*@ focus W<char>, pos; @*/
        out[pos] = five;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = one;
        /*@ focus RW<char>, pos + 1; @*/
        return pos + 2;
    } else if (digit == 7) {
        /*@ focus W<char>, pos; @*/
        out[pos] = five;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = one;
        /*@ focus RW<char>, pos + 1; @*/
        /*@ focus W<char>, pos + 2; @*/
        out[pos + 2] = one;
        /*@ focus RW<char>, pos + 2; @*/
        return pos + 3;
    } else if (digit == 8) {
        /*@ focus W<char>, pos; @*/
        out[pos] = five;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = one;
        /*@ focus RW<char>, pos + 1; @*/
        /*@ focus W<char>, pos + 2; @*/
        out[pos + 2] = one;
        /*@ focus RW<char>, pos + 2; @*/
        /*@ focus W<char>, pos + 3; @*/
        out[pos + 3] = one;
        /*@ focus RW<char>, pos + 3; @*/
        return pos + 4;
    } else {
        /*@ focus W<char>, pos; @*/
        out[pos] = one;
        /*@ focus RW<char>, pos; @*/
        /*@ focus W<char>, pos + 1; @*/
        out[pos + 1] = ten;
        /*@ focus RW<char>, pos + 1; @*/
        return pos + 2;
    }
}
char* p156_int_to_mini_romank(int number)
/*@ requires 1<=number && number<=1000; let cap=64;
    ensures let thousands=(number==1000 ? 1 : 0);
    let h=rem(number/100,10); let t=rem(number/10,10); let u=rem(number,10);
    let a=thousands+roman_width(h); let b=a+roman_width(t); let size=b+roman_width(u); 0<=size && size<64;
    take O=each(integer j; 0<=j && j<size) { RW<char>(array_shift<char>(return,j)) };
    (thousands==0 || O[0]==109);
    each(integer j; thousands<=j && j<a) { O[j]==roman_char(99,109,100,h,j-thousands) };
    each(integer j; a<=j && j<b) { O[j]==roman_char(120,99,108,t,j-a) };
    each(integer j; b<=j && j<size) { O[j]==roman_char(105,120,118,u,j-b) };
    each(integer j; 0<=j && j<size) { O[j]!=0 };
    take End=RW<char>(array_shift<char>(return,size)); End==0;
    take Spare=each(integer j; size+1<=j && j<64) { W<char>(array_shift<char>(return,j)) };
@*/
{
    int original = number;
    int k = 0;
    int h = 0;
    int t = 0;
    int o = 0;
    char *out = malloc_char_array(64);
    if (number == 1000) {
        /*@ focus W<char>, 0; @*/
        out[0] = 109;
        /*@ focus RW<char>, 0; @*/
        k = 1;
    }
    h = (number / 100) % 10;
    k = append_roman_digit(out, k, 99, 109, 100, h /*@ cap @*/) ;
    /*@ instantiate 0; @*/
    /*@ focus RW<char>, 0; @*/
    t = (number / 10) % 10;
    k = append_roman_digit(out, k, 120, 99, 108, t /*@ cap @*/) ;
    /*@ instantiate 0; @*/
    /*@ focus RW<char>, 0; @*/
    o = number % 10;
    k = append_roman_digit(out, k, 105, 120, 118, o /*@ cap @*/) ;
    /*@ instantiate 0; @*/
    /*@ focus RW<char>, 0; @*/
    /*@ focus W<char>, k; @*/
    out[k] = 0;
    /*@ focus RW<char>, k; @*/
    return out;
}

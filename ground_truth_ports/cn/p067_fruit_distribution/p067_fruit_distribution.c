int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function [rec] (integer) parsed(map<integer,integer> s,integer lo,integer hi) { hi<=lo ? 0 : 10*parsed(s,lo,hi-1)+(s[hi-1]-48) } @*/
int p067_fruit_distribution(char *s, int total)
/*@ requires cn_ghost integer n, integer h;
    take A=each(integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s,k)) };
    A[n]==0;
    0<=total && 1<=h && (h+12)<(n-8) && n<2147483647;
    A[h+0]==32 && A[h+1]==97 && A[h+2]==112 && A[h+3]==112 && A[h+4]==108 && A[h+5]==101 && A[h+6]==115 && A[h+7]==32 && A[h+8]==97 && A[h+9]==110 && A[h+10]==100 && A[h+11]==32;
    A[(n-8)+0]==32 && A[(n-8)+1]==111 && A[(n-8)+2]==114 && A[(n-8)+3]==97 && A[(n-8)+4]==110 && A[(n-8)+5]==103 && A[(n-8)+6]==101 && A[(n-8)+7]==115;
    each(integer k; 0<=k && k<h) { 48<=A[k] && A[k]<=57 };
    each(integer k; 0<=k && k<=h) { 0<=parsed(A,0,k) && parsed(A,0,k)<=2147483647 };
    each(integer k; 0<k && k<h) { parsed(A,0,k)<=214748363 };
    each(integer k; (h+12)<=k && k<(n-8)) { 48<=A[k] && A[k]<=57 };
    each(integer k; (h+12)<=k && k<=(n-8)) { 0<=parsed(A,(h+12),k) && parsed(A,(h+12),k)<=2147483647 };
    each(integer k; (h+12)<k && k<(n-8)) { parsed(A,(h+12),k)<=214748363 };
    each(integer k; (h<=k && k<(h+12)) || ((n-8)<=k && k<n)) { A[k]>0 && A[k]<=127 && (A[k]<48 || 57<A[k]) };
    -2147483648<=total-parsed(A,0,h) && total-parsed(A,0,h)<=2147483647;
    -2147483648<=total-parsed(A,0,h)-parsed(A,(h+12),(n-8)) && total-parsed(A,0,h)-parsed(A,(h+12),(n-8))<=2147483647;
    ensures return==total-parsed(A,0,h)-parsed(A,(h+12),(n-8));
    take R=each(integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s,k)) }; each(integer k; 0<=k && k<=n) { R[k]==A[k] };
@*/
{
    int num1 = -1;
    int num2 = -1;
    int cur = -1;
    int i;
    int slen = strlen(s /*@ n @*/) ;
    for (i = 0; i < slen; i++)
    /*@ inv {s} unchanged; {total} unchanged; take R=each(integer k; 0<=k && k<=n) { RW<char>(array_shift<char>(s,k)) }; R==A;
        0<=i && i<=slen && slen==n && num1==(i<=h ? -1 : parsed(A,0,h)) && num2==(i<=(n-8) ? -1 : parsed(A,(h+12),(n-8))) && cur==((0<i && i<=h) ? parsed(A,0,i) : (((h+12)<i && i<=(n-8)) ? parsed(A,(h+12),i) : -1)); @*/
    {
        /*@ instantiate i; @*/
        /*@ instantiate (i+1); @*/
        /*@ instantiate h; @*/
        /*@ instantiate (n-8); @*/
        /*@ focus RW<char>, i; @*/
        /*@ unfold parsed(A,0,0); @*/
        /*@ unfold parsed(A,(h+12),(h+12)); @*/
        /*@ unfold parsed(A,0,i+1); @*/
        /*@ unfold parsed(A,(h+12),i+1); @*/
        int chr = s[i];
        if (chr >= 48 && chr <= 57) {
            if (cur < 0) {
                cur = 0;
            }
            cur = cur * 10 + (chr - 48);
        } else if (cur >= 0) {
            if (num1 < 0) {
                num1 = cur;
            } else if (num2 < 0) {
                num2 = cur;
            }
            cur = -1;
        }
    }
    /*@ instantiate h; @*/
    /*@ instantiate (n-8); @*/
    if (cur >= 0) {
        if (num1 < 0) {
            num1 = cur;
        } else if (num2 < 0) {
            num2 = cur;
        }
    }
    if (num1 < 0) {
        num1 = 0;
    }
    if (num2 < 0) {
        num2 = 0;
    }
    return total - num1 - num2;
}

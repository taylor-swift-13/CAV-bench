int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) next_start(integer c,integer st) { (c==46 || c==63 || c==33 ? 1 : (c==32 ? st : 0)) }
function (integer) next_i(integer c,integer st) { (c==73 && st==1 ? 1 : 0) }
function (integer) increment(integer c,integer prev) { (c==32 && prev==1 ? 1 : 0) }
function [rec] (integer) bored(map<integer,integer> a,integer i,integer n,integer st,integer prev) {
    i>=n ? 0 : increment(a[i],prev)+bored(a,i+1,n,next_start(a[i],st),next_i(a[i],st))
} @*/
int p091_is_bored(char *S)
/*@ requires cn_ghost integer len;
    0<=len && len<2147483647;
    take A = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(S,k)) };
    A[len]==0;
    each (integer k; 0<=k && k<len) { 0<A[k] && A[k]<=127 };
    ensures return==bored(A,0,len,1,0);
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(S,k)) }; each (integer k; 0<=k && k<=len) { RA[k]==A[k] };
@*/
{
    int i;
    int isstart = 1;
    int isi = 0;
    int sum = 0;
    int n = strlen(S /*@ len @*/) ;
    for (i = 0; i < n; i++)
    /*@ inv     {S} unchanged;
    take RA = each (integer k; 0<=k && k<=len) { RW<char>(array_shift<char>(S,k)) }; RA==A;
        n==len; 0<=i && i<=n; 0<=sum && sum<=i; sum+bored(A,i,len,isstart,isi)==bored(A,0,len,1,0);
    @*/
    {
        /*@ unfold bored(A,i,len,isstart,isi); @*/
        /*@ focus RW<char>, i; @*/
        /*@ instantiate i; @*/
        int chr = S[i];
        if (chr == 32 && isi == 1) {
            isi = 0;
            sum += 1;
        }
        if (chr == 73 && isstart == 1) {
            isi = 1;
        } else {
            isi = 0;
        }
        if (chr != 32) {
            isstart = 0;
        }
        if (chr == 46 || chr == 63 || chr == 33) {
            isstart = 1;
        }
    }
    /*@ unfold bored(A,i,len,isstart,isi); @*/
    return sum;
}

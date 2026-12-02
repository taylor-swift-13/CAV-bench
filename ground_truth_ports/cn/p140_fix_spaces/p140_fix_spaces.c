char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n > 0;
    ensures !is_null(return);
        take U = each (integer k; 0 <= k && k < n) {W<char>(array_shift<char>(return,k))};
@*/
int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer len;
    0 <= len && len < 2147483647;
    take A = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) };
    A[len] == 0; each (integer k; 0 <= k && k < len) { A[k] != 0 };
    ensures take B = each (integer k; 0 <= k && k <= len) { RW<char>(array_shift<char>(s, k)) }; B == A; return == len;
@*/
/*@ function (integer) flush_size(integer s) {
    s==0 ? 0 : (s==2 ? 2 : 1)
}
function [rec] (integer) pending(map<integer,integer> a, integer i) {
    i<=0 ? 0 : (a[i-1]==32 ? pending(a,i-1)+1 : 0)
}
function [rec] (integer) emitted(map<integer,integer> a, integer i) {
    i<=0 ? 0 : emitted(a,i-1)+(a[i-1]==32 ? 0 : flush_size(pending(a,i-1))+1)
}
@*/
char *p140_fix_spaces(char *text)
/*@ requires cn_ghost integer len; 0<=len && len<2147483647;
    take A=each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(text,j)) };
    A[len]==0; each (integer j; 0<=j && j<len) { 0<A[j] && A[j]<=127 };
    ensures let prefix=emitted(A,len); let spaces=pending(A,len); let size=prefix+flush_size(spaces);
    0<=prefix && 0<=size && size<=len;
    take B=each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(text,j)) }; each (integer j; 0<=j && j<=len) { B[j]==A[j] };
    take O=each (integer j; 0<=j && j<size) { RW<char>(array_shift<char>(return,j)) };
    each (integer x; 0<=x && x<len && A[x]!=32) { 0<=emitted(A,x) && emitted(A,x)+flush_size(pending(A,x))<prefix && (pending(A,x)==0 || O[emitted(A,x)]==(pending(A,x)<=2 ? 95 : 45)) && (pending(A,x)!=2 || O[emitted(A,x)+1]==95) && O[emitted(A,x)+flush_size(pending(A,x))]==A[x] };
    (spaces==0 || O[prefix]==(spaces<=2 ? 95 : 45)) && (spaces!=2 || O[prefix+1]==95);
    each (integer j; 0<=j && j<size) { O[j]!=0 };
    take End=RW<char>(array_shift<char>(return,size)); End==0;
    take Spare=each (integer j; size+1<=j && j<len+1) { W<char>(array_shift<char>(return,j)) };
@*/
{
    int n = strlen(text /*@ len @*/) ;
    char *out = malloc_char_array(n + 1);
    int k = 0;
    int spacelen = 0;
    int i;
    /*@ unfold pending(A,0); @*/
    /*@ unfold emitted(A,0); @*/
    for (i = 0; i < n; i++)
    /*@ inv {text} unchanged; n==len && 0<=i && i<=len;
        k==emitted(A,i) && spacelen==pending(A,i);
        0<=k && 0<=spacelen && k+spacelen<=i;
        take B=each (integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(text,j)) }; B==A;
        take P=each (integer j; 0<=j && j<k) { RW<char>(array_shift<char>(out,j)) };
        take U=each (integer j; k<=j && j<len+1) { W<char>(array_shift<char>(out,j)) };
        each (integer x; 0<=x && x<i && A[x]!=32) { 0<=emitted(A,x) && emitted(A,x)+flush_size(pending(A,x))<k && (pending(A,x)==0 || P[emitted(A,x)]==(pending(A,x)<=2 ? 95 : 45)) && (pending(A,x)!=2 || P[emitted(A,x)+1]==95) && P[emitted(A,x)+flush_size(pending(A,x))]==A[x] };
        each (integer j; 0<=j && j<k) { P[j]!=0 };
    @*/
    {
        /*@ unfold pending(A,i+1); @*/
        /*@ unfold emitted(A,i+1); @*/
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        int c = text[i];
        if (c == 32) {
            spacelen = spacelen + 1;
        } else {
            if (spacelen == 1) {
                /*@ focus W<char>, k; @*/
                out[k] = 95;
                /*@ focus RW<char>, k; @*/
                k = k + 1;
            } else if (spacelen == 2) {
                /*@ focus W<char>, k; @*/
                out[k] = 95;
                /*@ focus RW<char>, k; @*/
                k = k + 1;
                /*@ focus W<char>, k; @*/
                out[k] = 95;
                /*@ focus RW<char>, k; @*/
                k = k + 1;
            } else if (spacelen > 2) {
                /*@ focus W<char>, k; @*/
                out[k] = 45;
                /*@ focus RW<char>, k; @*/
                k = k + 1;
            }
            spacelen = 0;
            /*@ focus W<char>, k; @*/
            out[k] = c;
            /*@ focus RW<char>, k; @*/
            k = k + 1;
        }
    }
    if (spacelen == 1) {
        /*@ focus W<char>, k; @*/
        out[k] = 95;
        /*@ focus RW<char>, k; @*/
        k = k + 1;
    } else if (spacelen == 2) {
        /*@ focus W<char>, k; @*/
        out[k] = 95;
        /*@ focus RW<char>, k; @*/
        k = k + 1;
        /*@ focus W<char>, k; @*/
        out[k] = 95;
        /*@ focus RW<char>, k; @*/
        k = k + 1;
    } else if (spacelen > 2) {
        /*@ focus W<char>, k; @*/
        out[k] = 45;
        /*@ focus RW<char>, k; @*/
        k = k + 1;
    }
    /*@ focus W<char>, k; @*/
    out[k] = 0;
    /*@ focus RW<char>, k; @*/
    return out;
}

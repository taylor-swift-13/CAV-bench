int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer size;
        0<=size && size<2147483647;
        take B=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(s,k)) };
        B[size]==0; each(integer k; 0<=k && k<size) { 0<B[k] && B[k]<=127 };
    ensures take R=each(integer k; 0<=k && k<=size) { RW<char>(array_shift<char>(s,k)) };
        R==B; return==size;
@*/
typedef struct {
    char** data;
    int size;
} StrArray;
StrArray *malloc_str_array_struct();
/*@ spec malloc_str_array_struct();
    requires true; ensures !is_null(return);
    take D=W<char **>(member_shift<StrArray>(return,data));
    take N=W<int>(member_shift<StrArray>(return,size));
@*/
char **malloc_char_ptr_array(int size);
/*@ spec malloc_char_ptr_array(integer size);
    requires 0<=size && size<2147483647; ensures !is_null(return); take U=each(integer k; 0<=k && k<size) { W<char *>(array_shift<char *>(return,k)) };
@*/
char *malloc_char_array(int size);
/*@ spec malloc_char_array(integer size);
    requires 0<size && size<2147483647; ensures !is_null(return); take U=each(integer k; 0<=k && k<size) { W<char>(array_shift<char>(return,k)) };
@*/
/*@ function (boolean) sep(integer c) { c==32 || c==44 }
predicate (pointer) Word(pointer slot,integer start,integer end,map<integer,integer> a) {
    take row=RW<char *>(slot);
    take chars=each(integer j; 0<=j && j<end-start) { RW<char>(array_shift<char>(row,j)) };
    assert(each(integer j; 0<=j && j<end-start) { chars[j]==a[start+j] });
    take final_cell=RW<char>(array_shift<char>(row,end-start)); return row;
} @*/
StrArray *words_string(char *s)
/*@ requires cn_ghost integer size,map<integer,integer> starts,map<integer,integer> counts,map<integer,integer> lo,map<integer,integer> hi; 0<=size && size+2<2147483647;
    take A=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(s,u)) };
    A[size]==0; each(integer j; 0<=j && j<size) { sep(A[j]) || (65<=A[j] && A[j]<=90) || (97<=A[j] && A[j]<=122) };
    each(integer j; 0<=j && j<size) { 0<A[j] && A[j]<=127 };
    starts[0]==-1 && counts[0]==0;
    each(integer t; 0<=t && t<size) {
    starts[t+1]==(sep(A[t]) ? -1 : (starts[t]<0 ? t : starts[t])) &&
    counts[t+1]==counts[t]+(sep(A[t]) && starts[t]>=0 ? 1 : 0) &&
    (!sep(A[t]) || starts[t]<0 || (lo[counts[t]]==starts[t] && hi[counts[t]]==t)) };
    starts[size]<0 || (lo[counts[size]]==starts[size] && hi[counts[size]]==size);
    let total=counts[size]+(starts[size]>=0 ? 1 : 0);
    ensures !is_null(return); take D=RW<char **>(member_shift<StrArray>(return,data)); !is_null(D); take N=RW<int>(member_shift<StrArray>(return,size)); N==total && 0<=N && N<=size+1;
    take Rows=each(integer r; 0<=r && r<N) { Word(array_shift<char *>(D,r),lo[r],hi[r],A) };
    take U=each(integer u; N<=u && u<size+1) { W<char *>(array_shift<char *>(D,u)) };
    take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(s,u)) }; B==A;
@*/
{
    int start = -1;
    int out_size = 0;
    int n = (int)strlen(s /*@ size @*/) ;
    StrArray *out = malloc_str_array_struct();
    out->size = 0;
    out->data = malloc_char_ptr_array(n + 1);
    char **data = out->data;
    int ch = 0;
    int len = 0;
    char *w = 0;
    for (int i = 0; i < n; i++)
    /*@ inv {s} unchanged; n==size; !is_null(out); !is_null(data);
        take D=RW<char **>(member_shift<StrArray>(out,data)); D==data; take N=RW<int>(member_shift<StrArray>(out,size)); N==out_size;
        take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(s,u)) }; B==A;
        take Rows=each(integer r; 0<=r && r<out_size) { Word(array_shift<char *>(data,r),lo[r],hi[r],A) };
        take U=each(integer u; out_size<=u && u<n+1) { W<char *>(array_shift<char *>(data,u)) };
        0<=i && i<=n; start==starts[i] && out_size==counts[i]; -1<=start && start<i; 0<=out_size && out_size<=i;
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        ch = s[i];
        if (ch == 32 || ch == 44) {
            if (start >= 0) {
                len = i - start;
                w = malloc_char_array(len + 1);
                for (int k = 0; k < len; k++)
                /*@ inv {s} unchanged; n==size; !is_null(out); !is_null(data);
                    take D=RW<char **>(member_shift<StrArray>(out,data)); D==data; take N=RW<int>(member_shift<StrArray>(out,size)); N==out_size;
                    take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(s,u)) }; B==A;
                    take Rows=each(integer r; 0<=r && r<out_size) { Word(array_shift<char *>(data,r),lo[r],hi[r],A) };
                    take U=each(integer u; out_size<=u && u<n+1) { W<char *>(array_shift<char *>(data,u)) };
                    0<=i && i<=n; start==starts[i] && out_size==counts[i]; -1<=start && start<i; 0<=out_size && out_size<=i;
                    0<=i && i<n; sep(A[i]); starts[i+1]==-1 && counts[i+1]==out_size+1; 0<=start; len==i-start; lo[out_size]==start && hi[out_size]==i; 0<=k && k<=len; !is_null(w);
                    take P=each(integer u; 0<=u && u<k) { RW<char>(array_shift<char>(w,u)) };
                    each(integer z; 0<=z && z<k) { P[z]==A[start+z] };
                    take V=each(integer u; k<=u && u<len+1) { W<char>(array_shift<char>(w,u)) };
                @*/
                {
                    /*@ instantiate start+k; @*/
                    /*@ focus RW<char>, start+k; @*/
                    /*@ focus W<char>, k; @*/
                    w[k] = s[start + k];
                    /*@ focus RW<char>, k; @*/
                }
                /*@ focus W<char>, len; @*/
                w[len] = '\0';
                /*@ instantiate start; @*/
                /*@ focus W<char *>, out_size; @*/
                data[out_size] = w;
                /*@ focus Word, out_size; @*/
                out_size++;
                out->size = out_size;
                start = -1;
            } else {
            }
        } else {
            if (start < 0) {
                start = i;
            }
        }
    }
    if (start >= 0) {
        len = n - start;
        w = malloc_char_array(len + 1);
        for (int k = 0; k < len; k++)
        /*@ inv {s} unchanged; n==size; !is_null(out); !is_null(data);
            take D=RW<char **>(member_shift<StrArray>(out,data)); D==data; take N=RW<int>(member_shift<StrArray>(out,size)); N==out_size;
            take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(s,u)) }; B==A;
            take Rows=each(integer r; 0<=r && r<out_size) { Word(array_shift<char *>(data,r),lo[r],hi[r],A) };
            take U=each(integer u; out_size<=u && u<n+1) { W<char *>(array_shift<char *>(data,u)) };
            0<=n && n<=n; start==starts[n] && out_size==counts[n]; -1<=start && start<n; 0<=out_size && out_size<=n;
            0<=start; len==n-start; lo[out_size]==start && hi[out_size]==n; 0<=k && k<=len; !is_null(w);
            take P=each(integer u; 0<=u && u<k) { RW<char>(array_shift<char>(w,u)) };
            each(integer z; 0<=z && z<k) { P[z]==A[start+z] };
            take V=each(integer u; k<=u && u<len+1) { W<char>(array_shift<char>(w,u)) };
        @*/
        {
            /*@ instantiate start+k; @*/
            /*@ focus RW<char>, start+k; @*/
            /*@ focus W<char>, k; @*/
            w[k] = s[start + k];
            /*@ focus RW<char>, k; @*/
        }
        /*@ focus W<char>, len; @*/
        w[len] = '\0';
        /*@ instantiate start; @*/
        /*@ focus W<char *>, out_size; @*/
        data[out_size] = w;
        /*@ focus Word, out_size; @*/
        out_size++;
        out->size = out_size;
        start = -1;
    }
    return out;
}

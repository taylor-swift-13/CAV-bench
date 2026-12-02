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
/*@ predicate (pointer) ParenGroup(pointer slot,integer start,integer end,map<integer,integer> a) {
    take row=RW<char *>(slot);
    take chars=each(integer j; 0<=j && j<end-start) { RW<char>(array_shift<char>(row,j)) };
    assert(each(integer j; 0<=j && j<end-start) { chars[j]==a[start+j] });
    take final_cell=RW<char>(array_shift<char>(row,end-start)); return row;
} @*/
StrArray *separate_paren_groups(char *paren_string)
/*@ requires cn_ghost integer size,map<integer,integer> depth,map<integer,integer> starts,map<integer,integer> counts,map<integer,integer> lo,map<integer,integer> hi;
    0<=size && size+2<2147483647;
    take A=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(paren_string,u)) }; A[size]==0; each(integer t; 0<=t && t<size) { 0<A[t] && A[t]<=127 };
    depth[0]==0 && starts[0]==-1 && counts[0]==0 && depth[size]==0;
    each(integer t; 0<=t && t<=size) { 0<=depth[t] && depth[t]<=t };
    each(integer t; 0<=t && t<size) {
    (A[t]==40 || A[t]==41 || (A[t]==32 && depth[t]==0)) &&
    (A[t]!=41 || depth[t]>0) &&
    depth[t+1]==depth[t]+(A[t]==40 ? 1 : (A[t]==41 ? -1 : 0)) &&
    starts[t+1]==(A[t]==40 && depth[t]==0 ? t : (A[t]==41 && depth[t]==1 ? -1 : starts[t])) &&
    counts[t+1]==counts[t]+(A[t]==41 && depth[t]==1 ? 1 : 0) &&
    (A[t]!=41 || depth[t]!=1 || (lo[counts[t]]==starts[t] && hi[counts[t]]==t+1)) };
    ensures !is_null(return); take D=RW<char **>(member_shift<StrArray>(return,data)); !is_null(D);
    take N=RW<int>(member_shift<StrArray>(return,size)); N==counts[size] && 0<=N && N<=size+1;
    take Rows=each(integer r; 0<=r && r<N) { ParenGroup(array_shift<char *>(D,r),lo[r],hi[r],A) };
    take U=each(integer u; N<=u && u<size+1) { W<char *>(array_shift<char *>(D,u)) };
    take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(paren_string,u)) }; B==A;
@*/
{
    int n = (int)strlen(paren_string /*@ size @*/) ;
    StrArray *out = malloc_str_array_struct();
    out->size = 0;
    out->data = malloc_char_ptr_array(n + 1);
    char **data = out->data;
    int out_size = 0;
    int level = 0;
    int start = -1;
    int ch = 0;
    int len = 0;
    for (int i = 0; i < n; i++)
    /*@ inv {paren_string} unchanged; n==size; !is_null(out); !is_null(data);
        take D=RW<char **>(member_shift<StrArray>(out,data)); D==data; take N=RW<int>(member_shift<StrArray>(out,size)); N==out_size;
        take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(paren_string,u)) }; B==A;
        take Rows=each(integer r; 0<=r && r<out_size) { ParenGroup(array_shift<char *>(data,r),lo[r],hi[r],A) };
        take U=each(integer u; out_size<=u && u<n+1) { W<char *>(array_shift<char *>(data,u)) };
        0<=i && i<=n; out_size==counts[i] && 0<=out_size && out_size<=i; start==starts[i];
        level==depth[i]; 0<=level && level<=i; level==0 ? start==-1 : (0<=start && start<i);
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        ch = paren_string[i];
        if (ch == 40) {
            if (level == 0) {
                start = i;
            }
            level = level + 1;
        } else {
            if (ch == 41) {
                level = level - 1;
                if (level == 0) {
                    len = i - start + 1;
                    char *row = malloc_char_array(len + 1);
                    for (int k = 0; k < len; k++)
                    /*@ inv {paren_string} unchanged; n==size; !is_null(out); !is_null(data);
                        take D=RW<char **>(member_shift<StrArray>(out,data)); D==data; take N=RW<int>(member_shift<StrArray>(out,size)); N==out_size;
                        take B=each(integer u; 0<=u && u<size+1) { RW<char>(array_shift<char>(paren_string,u)) }; B==A;
                        take Rows=each(integer r; 0<=r && r<out_size) { ParenGroup(array_shift<char *>(data,r),lo[r],hi[r],A) };
                        take U=each(integer u; out_size<=u && u<n+1) { W<char *>(array_shift<char *>(data,u)) };
                        0<=i && i<=n; out_size==counts[i] && 0<=out_size && out_size<=i; start==starts[i];
                        i<n; level==0; depth[i]==1 && A[i]==41; counts[i+1]==out_size+1 && starts[i+1]==-1 && depth[i+1]==0;
                        0<=start && start<i; lo[out_size]==start && hi[out_size]==i+1; len==i-start+1; 0<=k && k<=len; !is_null(row);
                        take P=each(integer u; 0<=u && u<k) { RW<char>(array_shift<char>(row,u)) };
                        each(integer z; 0<=z && z<k) { P[z]==A[start+z] };
                        take V=each(integer u; k<=u && u<len+1) { W<char>(array_shift<char>(row,u)) };
                    @*/
                    {
                        /*@ instantiate start+k; @*/
                        /*@ focus RW<char>, start+k; @*/
                        /*@ focus W<char>, k; @*/
                        row[k] = paren_string[start + k];
                        /*@ focus RW<char>, k; @*/
                    }
                    /*@ focus W<char>, len; @*/
                    row[len] = '\0';
                    /*@ focus W<char *>, out_size; @*/
                    data[out_size] = row;
                    /*@ focus ParenGroup, out_size; @*/
                    out_size++;
                    out->size = out_size;
                    start = -1;
                } else {
                }
            } else {
            }
        }
    }
    return out;
}

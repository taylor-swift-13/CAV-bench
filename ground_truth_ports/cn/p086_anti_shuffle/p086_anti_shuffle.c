/*@ datatype Letters { EndLetters {}, Letter { integer code, datatype Letters tail } }
function (integer) ascii_key(integer c) { rem(c<0 ? 0 : c,256) }
function [rec] (datatype Letters) insert_letter(integer c,datatype Letters word) {
    match word {
      EndLetters {} => { Letter{code:c,tail:word} }
      Letter { code:x,tail:rest } => {
        ascii_key(c)<=ascii_key(x) ? Letter{code:c,tail:word} : Letter{code:x,tail:insert_letter(c,rest)}
      }
    }
}
function [rec] (datatype Letters) sorted_word(map<integer,integer> a,integer off,integer n) {
    n<=0 ? EndLetters{} : insert_letter(a[off+n-1],sorted_word(a,off,n-1))
}
function [rec] (integer) index_letter(datatype Letters word,integer k) {
    match word {
      EndLetters {} => { 0 }
      Letter { code:x,tail:rest } => { k<=0 ? x : index_letter(rest,k-1) }
    }
}
function (integer) sorted_at(map<integer,integer> a,integer off,integer n,integer k) {
    index_letter(sorted_word(a,off,n),k)
}
@*/
int strlen(char *s);
/*@ spec strlen(pointer s);
    requires cn_ghost integer n; 0<=n && n<2147483647; take B=each(integer j; 0<=j && j<n+1) { RW<char>(array_shift<char>(s,j)) }; B[n]==0; each(integer j; 0<=j && j<n) { B[j]!=0 };
    ensures return==n; take R=each(integer j; 0<=j && j<n+1) { RW<char>(array_shift<char>(s,j)) }; each(integer j; 0<=j && j<n+1) { R[j]==B[j] };
@*/
char *malloc_char_array(int n);
/*@ spec malloc_char_array(integer n);
    requires n>0;
    ensures !is_null(return); take U=each(integer j; 0<=j && j<n) { W<char>(array_shift<char>(return,j)) };
@*/
void free_char_array(char *p,int init_size,int size);
/*@ spec free_char_array(pointer p,integer init_size,integer size);
    requires !is_null(p); 0<=init_size && init_size<=size; take B=each(integer j; 0<=j && j<init_size) { RW<char>(array_shift<char>(p,j)) }; take U=each(integer j; init_size<=j && j<size) { W<char>(array_shift<char>(p,j)) };
    ensures true;
@*/
void sort_char_array(char *p,int n);
/*@ spec sort_char_array(pointer p,integer n);
    requires cn_ghost map<integer,integer> input,integer off; 0<=n; take B=each(integer j; 0<=j && j<n) { RW<char>(array_shift<char>(p,j)) }; each(integer j; 0<=j && j<n) { B[j]==input[off+j] };
    ensures take R=each(integer j; 0<=j && j<n) { RW<char>(array_shift<char>(p,j)) }; each(integer j; 0<=j && j<n) { R[j]==sorted_at(input,off,n,j) }; each(integer j; off<=j && j<off+n) { R[j-off]==sorted_at(input,off,n,j-off) };
@*/
void copy_char_array(char *dst,int off,char *src,int len,int cap);
/*@ spec copy_char_array(pointer dst,integer off,pointer src,integer len,integer cap);
    requires cn_ghost map<integer,integer> joined; 0<=off && 0<=len && off+len<=cap; take B=each(integer j; 0<=j && j<off) { RW<char>(array_shift<char>(dst,j)) }; take U=each(integer j; off<=j && j<cap) { W<char>(array_shift<char>(dst,j)) }; take S=each(integer j; 0<=j && j<len) { RW<char>(array_shift<char>(src,j)) }; each(integer j; 0<=j && j<off) { B[j]==joined[j] }; each(integer j; off<=j && j<off+len) { S[j-off]==joined[j] };
    ensures take C=each(integer j; 0<=j && j<off+len) { RW<char>(array_shift<char>(dst,j)) }; each(integer j; 0<=j && j<off+len) { C[j]==joined[j] }; each(integer j; 0<=j && j<off) { C[j]==B[j] }; each(integer j; off<=j && j<off+len) { C[j]==S[j-off] }; take V=each(integer j; off+len<=j && j<cap) { W<char>(array_shift<char>(dst,j)) }; take T=each(integer j; 0<=j && j<len) { RW<char>(array_shift<char>(src,j)) }; each(integer j; 0<=j && j<len) { T[j]==S[j] };
@*/
char* p086_anti_shuffle(char *s)
/*@ requires cn_ghost integer len,map<integer,integer> start,map<integer,integer> endpos,map<integer,integer> expected;
    0<=len && len<2147483647;
    take A=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) };
    A[len]==0; each(integer j; 0<=j && j<len) { 0<A[j] && A[j]<256 };
    start[0]==0 && endpos[len]==len;
    each(integer j; 0<=j && j<=len) { 0<=start[j] && start[j]<=j && j<=endpos[j] && endpos[j]<=len };
    each(integer j; 0<=j && j<len) {
    start[j+1]==(A[j]==32 ? j+1 : start[j]) && endpos[j]==(A[j]==32 ? j : endpos[j+1]) &&
    expected[j]==(A[j]==32 ? 32 : sorted_at(A,start[j],endpos[j]-start[j],j-start[j])) &&
    0<expected[j] && expected[j]<256 };
    ensures take B=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) }; each(integer j; 0<=j && j<len+1) { B[j]==A[j] };
    take R=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(return,j)) }; R[len]==0; each(integer j; 0<=j && j<len) { R[j]==expected[j] };
@*/
{
    int n = strlen(s /*@ len @*/) ;
    int cap = n + 1;
    char *out = malloc_char_array(cap);
    char *cur = malloc_char_array(cap);
    int out_len = 0;
    int cur_len = 0;
    int i;
    for (i = 0; i < n; i++)
    /*@ inv {s} unchanged; n==len && cap==len+1 && 0<=i && i<=len;
        !is_null(out) && !is_null(cur); out_len==start[i] && cur_len==i-out_len && 0<=out_len && 0<=cur_len;
        each(integer j; out_len<=j && j<i) { start[j]==out_len && endpos[j]==endpos[i] && A[j]!=32 };
        take B=each(integer j; 0<=j && j<len+1) { RW<char>(array_shift<char>(s,j)) }; each(integer j; 0<=j && j<len+1) { B[j]==A[j] };
        take O=each(integer j; 0<=j && j<out_len) { RW<char>(array_shift<char>(out,j)) }; each(integer j; 0<=j && j<out_len) { O[j]==expected[j] };
        take U=each(integer j; out_len<=j && j<cap) { W<char>(array_shift<char>(out,j)) };
        take C=each(integer j; 0<=j && j<cur_len) { RW<char>(array_shift<char>(cur,j)) }; each(integer j; 0<=j && j<cur_len) { C[j]==A[out_len+j] };
        take V=each(integer j; cur_len<=j && j<cap) { W<char>(array_shift<char>(cur,j)) };
    @*/
    {
        /*@ instantiate i; @*/
        /*@ focus RW<char>, i; @*/
        if (s[i] != 32) {
            /*@ focus W<char>, cur_len; @*/
            cur[cur_len] = s[i];
            /*@ focus RW<char>, cur_len; @*/
            cur_len = cur_len + 1;
        } else {
            sort_char_array(cur, cur_len /*@ A,out_len @*/) ;
            copy_char_array(out, out_len, cur, cur_len, cap /*@ expected @*/)
            ;
            out_len = out_len + cur_len;
            cur_len = 0;
            /*@ focus W<char>, out_len; @*/
            out[out_len] = 32;
            /*@ focus RW<char>, out_len; @*/
            out_len = out_len + 1;
        }
    }
    sort_char_array(cur, cur_len /*@ A,out_len @*/) ;
    copy_char_array(out, out_len, cur, cur_len, cap /*@ expected @*/)
    ;
    out_len = out_len + cur_len;
    free_char_array(cur, cur_len, cap)
    ;
    cur_len = 0;
    /*@ focus W<char>, out_len; @*/
    out[out_len] = 0;
    /*@ focus RW<char>, out_len; @*/
    return out;
}

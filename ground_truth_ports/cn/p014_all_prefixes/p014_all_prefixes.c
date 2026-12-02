int strlen(char *s);
char *memcpy(char *dest,char *src,int n);
#ifdef __cerb__
[[cerb::byte]] typedef unsigned char byte;
#endif
/*@ spec strlen(pointer s);
    requires cn_ghost integer size;
        0<=size && size<2147483647;
        take B=each(integer k; 0<=k && k<size) { RW<byte>(array_shift<byte>(s,k)) };
        take nul=RW<char>(array_shift<char>(s,size)); nul==0; each(integer k; 0<=k && k<size) { is_some(B[k]) && 0<(integer)get_opt(B[k]) && (integer)get_opt(B[k])<=127 };
    ensures take R=each(integer k; 0<=k && k<size) { RW<byte>(array_shift<byte>(s,k)) };
        take end=RW<char>(array_shift<char>(s,size)); end==0; R==B; return==size;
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
    requires 0<size && size<2147483647; ensures !is_null(return); take U=each(integer k; 0<=k && k<size-1) { W<byte>(array_shift<byte>(return,k)) }; take tail=W<char>(array_shift<char>(return,size-1));
@*/
/*@ predicate (pointer) PrefixRow(pointer cell, integer length, map<integer,integer> orig) {
    take row=RW<char *>(cell);
    take Chars=each(integer k; 0<=k && k<length) { RW<byte>(array_shift<byte>(row,k)) };
    assert(each(integer k; 0<=k && k<length) { is_some(Chars[k]) && (integer)get_opt(Chars[k])==orig[k] });
    take final_byte=RW<char>(array_shift<char>(row,length));
    return row;
} @*/
StrArray *all_prefixes(char* str)
/*@ requires cn_ghost integer len,map<integer,integer> orig; 0<=len && len<=100; take A=each(integer k; 0<=k && k<len) { RW<byte>(array_shift<byte>(str,k)) };
    take end=RW<char>(array_shift<char>(str,len)); end==0; each(integer k; 0<=k && k<len) { is_some(A[k]) && (integer)get_opt(A[k])==orig[k] && 0<orig[k] && orig[k]<=127 };
    ensures !is_null(return); take D=RW<char **>(member_shift<StrArray>(return,data)); !is_null(D); take N=RW<int>(member_shift<StrArray>(return,size)); N==len;
    take Rows=each(integer r; 0<=r && r<len) { PrefixRow(array_shift<char *>(D,r),r+1,orig) };
    take B=each(integer k; 0<=k && k<len) { RW<byte>(array_shift<byte>(str,k)) }; take tail=RW<char>(array_shift<char>(str,len)); tail==0; each(integer k; 0<=k && k<len) { is_some(B[k]) && (integer)get_opt(B[k])==orig[k] };
@*/
{
    int n = (int)strlen(str /*@ len @*/) ;
    StrArray *out = malloc_str_array_struct();
    out->size = n;
    out->data = malloc_char_ptr_array(n);
    char **data = out->data;
    char *cur = 0;
    for (int i=0;i<n;i++)
    /*@ inv {str} unchanged; 0<=i && i<=n && n==len && !is_null(out);
        take D=RW<char **>(member_shift<StrArray>(out,data)); !is_null(D); take N=RW<int>(member_shift<StrArray>(out,size)); N==len; D==data;
        take B=each(integer k; 0<=k && k<len) { RW<byte>(array_shift<byte>(str,k)) }; take tail=RW<char>(array_shift<char>(str,len)); tail==0; each(integer k; 0<=k && k<len) { is_some(B[k]) && (integer)get_opt(B[k])==orig[k] };
        take Rows=each(integer r; 0<=r && r<i) { PrefixRow(array_shift<char *>(data,r),r+1,orig) };
        take U=each(integer k; i<=k && k<n) { W<char *>(array_shift<char *>(data,k)) };
    @*/
    {
        cur = malloc_char_array(i + 2);
        memcpy(cur, str, i + 1) ;
        cur[i+1] = '\0';
        /*@ focus W<char *>, i; @*/
        data[i] = cur;
        /*@ focus PrefixRow, i; @*/
    }
    return out;
}

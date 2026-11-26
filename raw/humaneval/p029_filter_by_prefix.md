# P029 Filter by prefix

## Problem (HumanEval 29)

Filter an input vector of strings only for ones that start with a given prefix.
>>> p029_filter_by_prefix({}, "a")
{}
>>> p029_filter_by_prefix({"abc", "bcd", "cde", "vector"}, "a")
{"abc", "vector"}

## Stub Function Specifications

Contract stage must preserve every helper/external function called by the reference implementation as an explicit stub with a function contract. Implement logical meaning with definition-only Coq in the companion `.v`. Do not use `Axiom`, `Parameter`, `Hypothesis`, `Admitted`, or proof-only assumptions for stub semantics.

### `strlen`

Coq model: strings are represented by `str : list Z`; memory stores `str` followed by one zero terminator via `store_string`.

Contract shape:

```c
int strlen(char *s)
/*@ With str
    Require valid_string(str) && string_length(str) < INT_MAX && store_string(s, str)
    Ensure __return == string_length(str) && store_string(s, str)
*/;
```

### `malloc` for `char **` arrays

Raw allocation pattern: `(char**)malloc((size_t)size * sizeof(char*))`. In QCP input, replace it with a typed allocator stub.

Contract shape:

```c
char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;
```

### `strncmp`

Coq model: `strncmp_result(str1, str2, n, ret)` captures C `strncmp` comparison over at most `n` characters.

Contract shape:

```c
int strncmp(char *s1, char *s2, int n)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            0 <= n && n < INT_MAX &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strncmp_result(str1, str2, n, __return) &&
           store_string(s1, str1) * store_string(s2, str2)
*/;
```

## Reference Implementation

```c
typedef struct {
    char** data;
    int size;
} StrArray;

StrArray p029_filter_by_prefix(char** strings, int strings_size, const char* prefix){
    StrArray out;
    int plen = (int)strlen(prefix);
    out.size = 0;
    out.data = (char**)malloc((size_t)strings_size * sizeof(char*));
    if (out.data == NULL) return out;
    for (int i=0;i<strings_size;i++)
        if (strncmp(strings[i], prefix, (size_t)plen)==0) out.data[out.size++] = strings[i];
    return out;
}
```

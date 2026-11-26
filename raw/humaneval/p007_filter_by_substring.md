# P007 Filter by substring

## Problem (HumanEval 7)

Filter an input vector of strings only for ones that contain given substring
>>> p007_filter_by_substring({}, "a")
{}
>>> p007_filter_by_substring({"abc", "bacd", "cde", "vector"}, "a")
{"abc", "bacd", "vector"}

## Stub Function Specifications

Contract stage must preserve every helper/external function called by the reference implementation as an explicit stub with a function contract. Implement logical meaning with definition-only Coq in the companion `.v`. Do not use `Axiom`, `Parameter`, `Hypothesis`, `Admitted`, or proof-only assumptions for stub semantics.

### `malloc` for `char **` arrays

Raw allocation pattern: `(char**)malloc((size_t)size * sizeof(char*))`. In QCP input, replace it with a typed allocator stub.

Contract shape:

```c
char **malloc_char_ptr_array(int size)
/*@ Require 0 <= size && size < INT_MAX && emp
    Ensure __return != 0 && PtrArray::undef_full(__return, size)
*/;
```

### `strstr`

Coq model: `strstr_result(str1, str2, ret, s1)` relates the two string payloads and the returned pointer. If this relation is not in the original QCP string library, define it in the problem-private `.v` file.

Contract shape:

```c
char *strstr(char *s1, char *s2)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strstr_result(str1, str2, __return, s1) &&
           store_string(s1, str1) * store_string(s2, str2)
*/;
```

## Reference Implementation

```c
typedef struct {
    char** data;
    int size;
} StrArray;

StrArray p007_filter_by_substring(char** strings, int strings_size, const char* substring){
    StrArray out;
    out.size = 0;
    out.data = (char**)malloc((size_t)strings_size * sizeof(char*));
    if (out.data == NULL) return out;
    for (int i=0;i<strings_size;i++)
    {
        if (strstr(strings[i], substring)!=NULL)
            out.data[out.size++] = strings[i];
    }
    return out;
}
```

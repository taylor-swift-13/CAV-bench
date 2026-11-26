# P158 Find max

## Problem (HumanEval 158)

Write a function that accepts a vector of strings.
The vector contains different words. Return the word with maximum number
of unique characters. If multiple strings have maximum number of unique
characters, return the one which comes first in lexicographical order.

p158_find_max({"name", "of", 'string"}) == 'string"
p158_find_max({"name", "enam", "game"}) == "enam"
p158_find_max({"aaaaaaa", "bb" ,"cc"}) == "aaaaaaa"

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

### `strcmp`

Coq model: `strcmp_result(str1, str2, ret)` captures C lexicographic comparison of two zero-terminated strings.

Contract shape:

```c
int strcmp(char *s1, char *s2)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strcmp_result(str1, str2, __return) &&
           store_string(s1, str1) * store_string(s2, str2)
*/;
```

## Reference Implementation

```c
const char* p158_find_max(char** words, int words_size){
    const char* max="";
    int maxu=0;
    for (int i=0;i<words_size;i++)
    {
        int seen[256] = {0};
        int unique = 0;
        for (size_t j=0;j<strlen(words[i]);j++)
            if (!seen[(unsigned char)words[i][j]]) {
                seen[(unsigned char)words[i][j]] = 1;
                unique += 1;
            }
        if (unique>maxu || (unique==maxu && strcmp(words[i], max) < 0))
        {
            max=words[i];
            maxu=unique;
        }
    }
    return max;
}
```

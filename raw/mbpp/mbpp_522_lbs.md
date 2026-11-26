# MBPP 522 Lbs

## Problem

Write a function to find the longest bitonic subsequence for the given array.

## Signature

- Python: `lbs(arr: List[int]) -> int`
- C entrypoint: `mbpp_522_lbs`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert lbs([0 , 8 , 4, 12, 2, 10 , 6 , 14 , 1 , 9 , 5 , 13, 3, 11 , 7 , 15]) == 7`
- `assert lbs([1, 11, 2, 10, 4, 5, 2, 1]) == 6`
- `assert lbs([80, 60, 30, 40, 20, 10]) == 5`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 522.
- Translation note: Manual C reference translation for the official validation task; Python containers and library values are represented with explicit C structs.

## Original Python Implementation

```python
def lbs(arr): 
	n = len(arr) 
	lis = [1 for i in range(n+1)] 
	for i in range(1 , n): 
		for j in range(0 , i): 
			if ((arr[i] > arr[j]) and (lis[i] < lis[j] +1)): 
				lis[i] = lis[j] + 1
	lds = [1 for i in range(n+1)] 
	for i in reversed(range(n-1)): 
		for j in reversed(range(i-1 ,n)): 
			if(arr[i] > arr[j] and lds[i] < lds[j] + 1): 
				lds[i] = lds[j] + 1
	maximum = lis[0] + lds[0] - 1
	for i in range(1 , n): 
		maximum = max((lis[i] + lds[i]-1), maximum) 
	return maximum
```

## Reference Implementation

```c
void *malloc(unsigned long size);

typedef struct {
    int *data;
    int size;
} IntArray;

typedef struct {
    double *data;
    int size;
} DoubleArray;

typedef struct {
    char *data;
    int size;
} CharArray;

typedef struct {
    char **data;
    int size;
} StringArray;

typedef struct {
    int **rows;
    int *sizes;
    int rows_count;
} IntMatrix;

typedef struct {
    char ***rows;
    int *sizes;
    int rows_count;
} StringMatrix;

typedef struct {
    int first;
    int second;
} IntPair;

typedef struct {
    int key;
    int value;
} IntCountEntry;

typedef struct {
    IntCountEntry *data;
    int size;
} IntCountMap;

typedef struct {
    int tag;
    int int_value;
    double double_value;
    char *string_value;
} MixedValue;

typedef struct {
    MixedValue *data;
    int size;
} MixedArray;

typedef struct MBPPNestedInt {
    int is_atom;
    int value;
    struct MBPPNestedInt *items;
    int size;
} MBPPNestedInt;

typedef struct {
    int is_some;
    int value;
} OptionalInt;

typedef struct {
    int is_int;
    int value;
    char *message;
} IntOrString;

typedef struct {
    int *data;
    int size;
} EmptyDictArray;

typedef struct {
    int key;
    IntArray values;
} IntListEntry;

typedef struct {
    IntListEntry *data;
    int size;
} IntListMap;

typedef struct {
    IntPair *data;
    int size;
} IntPairArray;

typedef struct {
    char *name;
    double price;
} Item;

typedef struct {
    Item *data;
    int size;
} ItemArray;

typedef struct {
    double magnitude;
    double angle;
    double rect_real;
    double rect_imag;
} PolarRectResult;

typedef struct {
    int total;
    double average;
} SumAverageResult;

typedef struct {
    int min_length;
    IntArray list;
} MinLengthResult;

typedef struct {
    int byte_size;
} AnyTuple;

static int mbpp_strlen(char *s) {
    int n = 0;
    while (s[n] != '\0') {
        n = n + 1;
    }
    return n;
}

static char *mbpp_alloc_string(int n) {
    char *out = (char *)malloc((unsigned long)(n + 1));
    out[n] = '\0';
    return out;
}

static char *mbpp_copy_string(char *s) {
    int n = mbpp_strlen(s);
    char *out = mbpp_alloc_string(n);
    for (int i = 0; i < n; i++) {
        out[i] = s[i];
    }
    return out;
}

static int mbpp_streq(char *a, char *b) {
    int i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) {
            return 0;
        }
        i = i + 1;
    }
    return a[i] == b[i];
}

static int mbpp_is_upper(char c) {
    return c >= 'A' && c <= 'Z';
}

static int mbpp_is_lower(char c) {
    return c >= 'a' && c <= 'z';
}

static int mbpp_is_digit(char c) {
    return c >= '0' && c <= '9';
}

static int mbpp_is_alnum(char c) {
    return mbpp_is_upper(c) || mbpp_is_lower(c) || mbpp_is_digit(c) || c == '_';
}

static char mbpp_to_upper(char c) {
    if (mbpp_is_lower(c)) {
        return (char)(c - ('a' - 'A'));
    }
    return c;
}

static char mbpp_to_lower(char c) {
    if (mbpp_is_upper(c)) {
        return (char)(c + ('a' - 'A'));
    }
    return c;
}

static IntArray mbpp_make_int_array(int size) {
    IntArray out;
    out.size = size;
    out.data = (int *)malloc((unsigned long)(sizeof(int) * size));
    return out;
}

static CharArray mbpp_make_char_array(int size) {
    CharArray out;
    out.size = size;
    out.data = (char *)malloc((unsigned long)(sizeof(char) * size));
    return out;
}

static StringArray mbpp_make_string_array(int size) {
    StringArray out;
    out.size = size;
    out.data = (char **)malloc((unsigned long)(sizeof(char *) * size));
    return out;
}

static IntArray mbpp_copy_int_array(int *data, int size) {
    IntArray out = mbpp_make_int_array(size);
    for (int i = 0; i < size; i++) {
        out.data[i] = data[i];
    }
    return out;
}

static void mbpp_sort_ints(int *a, int n) {
    for (int i = 1; i < n; i++) {
        int key = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > key) {
            a[j + 1] = a[j];
            j = j - 1;
        }
        a[j + 1] = key;
    }
}

static int mbpp_contains_int(int *a, int n, int x) {
    for (int i = 0; i < n; i++) {
        if (a[i] == x) {
            return 1;
        }
    }
    return 0;
}

static int mbpp_abs_int(int x) {
    if (x < 0) {
        return -x;
    }
    return x;
}

static int mbpp_max_int(int a, int b) {
    if (a > b) {
        return a;
    }
    return b;
}

static int mbpp_min_int(int a, int b) {
    if (a < b) {
        return a;
    }
    return b;
}

static double mbpp_sqrt_newton(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double guess = x;
    if (guess < 1.0) {
        guess = 1.0;
    }
    for (int i = 0; i < 32; i++) {
        guess = 0.5 * (guess + x / guess);
    }
    return guess;
}

static double mbpp_round2(double x) {
    long long scaled;
    if (x >= 0.0) {
        scaled = (long long)(x * 100.0 + 0.5);
    } else {
        scaled = (long long)(x * 100.0 - 0.5);
    }
    return ((double)scaled) / 100.0;
}

static int mbpp_digits10(int x) {
    int n = 1;
    while (x >= 10) {
        x = x / 10;
        n = n + 1;
    }
    return n;
}

static char *mbpp_big_pow_decimal(int base, int exp) {
    int digits[4096];
    int len = 1;
    digits[0] = 1;
    for (int e = 0; e < exp; e++) {
        int carry = 0;
        for (int i = 0; i < len; i++) {
            int value = digits[i] * base + carry;
            digits[i] = value % 10;
            carry = value / 10;
        }
        while (carry > 0) {
            digits[len] = carry % 10;
            carry = carry / 10;
            len = len + 1;
        }
    }
    char *out = mbpp_alloc_string(len);
    for (int i = 0; i < len; i++) {
        out[i] = (char)('0' + digits[len - 1 - i]);
    }
    return out;
}

static int mbpp_word_contains_phrase(char *word, char *phrase) {
    int wn = mbpp_strlen(word);
    int pn = mbpp_strlen(phrase);
    if (pn == 0) {
        return 1;
    }
    for (int i = 0; i + pn <= wn; i++) {
        int ok = 1;
        for (int j = 0; j < pn; j++) {
            if (word[i + j] != phrase[j]) {
                ok = 0;
            }
        }
        if (ok) {
            return 1;
        }
    }
    return 0;
}

static int mbpp_write_int(char *out, int x) {
    char tmp[32];
    int n = 0;
    if (x == 0) {
        out[0] = '0';
        return 1;
    }
    if (x < 0) {
        out[0] = '-';
        return 1 + mbpp_write_int(out + 1, -x);
    }
    while (x > 0) {
        tmp[n] = (char)('0' + (x % 10));
        x = x / 10;
        n = n + 1;
    }
    for (int i = 0; i < n; i++) {
        out[i] = tmp[n - 1 - i];
    }
    return n;
}

static char *mbpp_format_range_word(int start, int end, char *text, int begin, int len) {
    char *out = mbpp_alloc_string(64 + len);
    int pos = 0;
    pos = pos + mbpp_write_int(out + pos, start);
    out[pos] = '-';
    pos = pos + 1;
    pos = pos + mbpp_write_int(out + pos, end);
    out[pos] = ':';
    out[pos + 1] = ' ';
    pos = pos + 2;
    for (int i = 0; i < len; i++) {
        out[pos + i] = text[begin + i];
    }
    out[pos + len] = '\0';
    return out;
}

int mbpp_522_lbs(int *arr, int arr_size) {
    int n = arr_size;
    int *lis = (int *)malloc((unsigned long)(sizeof(int) * n));
    int *lds = (int *)malloc((unsigned long)(sizeof(int) * n));
    for (int i = 0; i < n; i++) {
        lis[i] = 1;
        lds[i] = 1;
    }
    for (int i = 1; i < n; i++) {
        for (int j = 0; j < i; j++) {
            if (arr[i] > arr[j] && lis[i] < lis[j] + 1) {
                lis[i] = lis[j] + 1;
            }
        }
    }
    for (int i = n - 2; i >= 0; i--) {
        for (int j = n - 1; j > i; j--) {
            if (arr[i] > arr[j] && lds[i] < lds[j] + 1) {
                lds[i] = lds[j] + 1;
            }
        }
    }
    int best = 0;
    for (int i = 0; i < n; i++) {
        best = mbpp_max_int(best, lis[i] + lds[i] - 1);
    }
    return best;
}
```

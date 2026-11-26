# MBPP 570 Remove Words

## Problem

Write a function to remove words from a given list of strings containing a character or string.

## Signature

- Python: `remove_words(list1: List[str], charlist: List[str]) -> List[str]`
- C entrypoint: `mbpp_570_remove_words`
- C translation: scalar Python `int`/`bool` values use C `int`, `float` uses `double`, `List[int]` parameters are represented as `int *name, int name_size`, and non-scalar Python containers use the explicit structs shown in the C code.

## Tests

- `assert remove_words(['Red color', 'Orange#', 'Green', 'Orange @', "White"],['#', 'color', '@'])==['Red', '', 'Green', 'Orange', 'White']`
- `assert remove_words(['Red &', 'Orange+', 'Green', 'Orange @', 'White'],['&', '+', '@'])==['Red', '', 'Green', 'Orange', 'White']`
- `assert remove_words(['Red &', 'Orange+', 'Green', 'Orange @', 'White'],['@'])==['Red &', 'Orange+', 'Green', 'Orange', 'White']`

## Source

- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`.
- Task id: 570.
- Translation note: Manual C reference translation for the official validation task; Python containers and library values are represented with explicit C structs.

## Original Python Implementation

```python
def remove_words(list1, charlist):
    new_list = []
    for line in list1:
        new_words = ' '.join([word for word in line.split() if not any([phrase in word for phrase in charlist])])
        new_list.append(new_words)
    return new_list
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

StringArray mbpp_570_remove_words(StringArray list1, StringArray charlist) {
    StringArray out = mbpp_make_string_array(list1.size);
    for (int i = 0; i < list1.size; i++) {
        char *line = list1.data[i];
        int n = mbpp_strlen(line);
        char *buf = mbpp_alloc_string(n);
        int pos = 0;
        int j = 0;
        int emitted = 0;
        while (j < n) {
            while (j < n && line[j] == ' ') {
                j = j + 1;
            }
            int start = j;
            while (j < n && line[j] != ' ') {
                j = j + 1;
            }
            int len = j - start;
            char word[128];
            for (int k = 0; k < len; k++) {
                word[k] = line[start + k];
            }
            word[len] = '\0';
            int remove = 0;
            for (int c = 0; c < charlist.size; c++) {
                if (mbpp_word_contains_phrase(word, charlist.data[c])) {
                    remove = 1;
                }
            }
            if (!remove && len > 0) {
                if (emitted) {
                    buf[pos] = ' ';
                    pos = pos + 1;
                }
                for (int k = 0; k < len; k++) {
                    buf[pos + k] = word[k];
                }
                pos = pos + len;
                emitted = 1;
            }
        }
        buf[pos] = '\0';
        out.data[i] = buf;
    }
    return out;
}
```

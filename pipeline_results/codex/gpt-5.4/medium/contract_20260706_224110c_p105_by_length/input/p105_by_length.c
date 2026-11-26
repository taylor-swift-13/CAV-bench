#include "verification_stdlib.h"
#include "verification_list.h"
#include "int_array_def.h"
#include "char_array_def.h"

typedef struct {
  const char **data;
  int size;
} StrArray;

void *malloc(unsigned long size);
void free(void *ptr);
void qsort(void *base, unsigned long nmemb, unsigned long size,
           int (*compar)(const void *, const void *));

/*@ Extern Coq (CharPtrArray2::full : Z -> Z -> list (list Z) -> Assertion)
               (descending_filtered_digits : list Z -> list Z -> Prop)
               (digit_name_rows : list Z -> list (list Z) -> Prop)
*/
/*@ Import Coq Require Import p105_by_length */

static int cmp_int(const void *a, const void *b) {
  int x = *(const int *)a;
  int y = *(const int *)b;
  return (x > y) - (x < y);
}

StrArray p105_by_length(const int *arr, int arr_size)
/*@ With l
    Require 0 <= arr_size &&
            arr_size <= INT_MAX / sizeof(int) &&
            arr_size <= INT_MAX / sizeof(char *) &&
            Zlength(l) == arr_size &&
            IntArray::full(arr, arr_size, l)
    Ensure IntArray::full(arr, arr_size, l) &&
           ((__return.data == 0 && __return.size == 0) ||
            (exists digits rows,
                descending_filtered_digits(l, digits) &&
                digit_name_rows(digits, rows) &&
                __return.size == Zlength(digits) &&
                0 <= __return.size && __return.size <= arr_size &&
                CharPtrArray2::full(__return.data, __return.size, rows)))
*/
{
  static const char *numto[] = {
      "Zero", "One", "Two",   "Three", "Four",
      "Five", "Six", "Seven", "Eight", "Nine"};
  StrArray out;
  int *tmp = (int *)malloc((unsigned long)arr_size * sizeof(int));

  out.size = 0;
  out.data = (const char **)malloc((unsigned long)arr_size * sizeof(char *));
  if (tmp == 0 || out.data == 0) {
    free(tmp);
    free(out.data);
    out.data = 0;
    out.size = 0;
    return out;
  }

  for (int i = 0; i < arr_size; ++i) {
    tmp[i] = arr[i];
  }
  qsort(tmp, (unsigned long)arr_size, sizeof(int), cmp_int);
  for (int i = arr_size - 1; i >= 0; --i) {
    if (tmp[i] >= 1 && tmp[i] <= 9) {
      out.data[out.size++] = numto[tmp[i]];
    }
  }

  free(tmp);
  return out;
}

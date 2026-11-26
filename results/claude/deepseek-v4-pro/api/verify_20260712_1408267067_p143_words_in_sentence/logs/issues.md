# Issues for p143_words_in_sentence

## contract_program_mismatch_blocker: QCP strategy system limitation with nested while loops and CharArray

### Failure Gate
Symexec fails at the inner while loop condition `sentence[i] == 32` (line 133) with error: "Cannot derive the precondition of Memory Read."

### Key Error
`fatal error: Cannot derive the precondition of Memory Read. in ... line 133:8`

### Root Cause
The QCP strategy system has a fundamental limitation when `CharArray::full` is used for reading in **nested while loop conditions**:

1. **`CharArray::full` does not work for reading in nested while loop conditions**: The strategy id:1 (`CharArray::full` → `store`) is not triggered when the read occurs in a nested while loop condition. The same strategy works for non-nested while loops and for reads inside loop bodies.

2. **`store_string` and `CharArray::seg` work for reading but interfere with `CharArray::undef_seg` for writing**: Even when used for different pointers, having `store_string` or `CharArray::seg` in the same state as `CharArray::undef_seg` causes "Assign Exec fail" on writes. This was confirmed through isolated test cases.

3. **The function's contract uses `CharArray::full`**: The Require has `CharArray::full(sentence, len + 1, app(l, cons(0, nil)))` and the `strlen` call returns `CharArray::full`. There is no supported conversion from `CharArray::full` to `store_string` or `CharArray::seg` that would allow reading without breaking writing.

### Affected Paths
- Inner while loop: `while (i < n && sentence[i] == 32)` - space-skipping loop
- Inner while loop: `while (i < n && sentence[i] != 32)` - word-scanning loop
- All subsequent writes to `out[out_len]` are also affected when workarounds for reading are attempted

### Attempted Workarounds
1. `CharArray::full` at position 0, 1, 2: all fail for reading in nested loops
2. `store_string` declared via `Extern Coq`: works for reading, breaks `CharArray::undef_seg` writes
3. `CharArray::seg` split at position `i`: works for reading, breaks `CharArray::undef_seg` writes
4. Both `CharArray::full` + `store_string` in invariant: same write interference
5. `Assert` to drop `store_string` before write: `Assert` cannot find local variables in scope
6. `store` + `CharArray::missing_i` predicates: syntax error in annotation

### Why Cannot Be Fixed by Annotation/Proof
- The program contains nested while loops that read from `sentence[i]` (cannot modify C code)
- The contract uses `CharArray::full` for the sentence (cannot modify contract)
- No combination of QCP predicates allows both reading in nested while loops AND writing to `CharArray::undef_seg`
- This is a limitation of the QCP strategy system, not an annotation deficiency

### Recommended Action
Return to Contract/user decision. The case requires either:
- A QCP strategy system update to support `CharArray::full` reads in nested while loops, OR
- A contract change to use `store_string` instead of `CharArray::full` for the sentence, OR
- A program restructure to avoid nested while loops with array reads in conditions
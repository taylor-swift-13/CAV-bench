# Issues

## contract_program_mismatch_blocker: PtrArray write operations not supported by symexec

### Failure gate
The symexec cannot handle writes to `PtrArray` (pointer array) elements. The assignment `data[out_size] = row` at line 150 of the annotated C file consistently fails with `Assign Exec fail`.

### Key error
```
fatal error: Assign Exec fail in verify_20260803_23315020223_p001_separate_paren_groups.c:150:20
```

### Root cause analysis

1. **PtrArray strategies not available**: The symexec binary has built-in `PtrArray.full` and `PtrArray.undef_full` predicates, but these only support structural matching at the Contract boundary level. The binary does NOT have strategies for element-level reads/writes (seg, undef_seg, missing_i, undef_missing_i).

2. **Strategy file approach failed**: Multiple attempts to create a `ptr_array.strategies` file with element-level strategies for `PtrArray` all failed. The strategy file was successfully parsed by the symexec, but the strategies never matched during execution. This indicates the symexec binary lacks the internal machinery to decompose `PtrArray` predicates into individual `data_at` elements.

3. **No existing examples of pointer array writes**: A comprehensive search of the QCP codebase (`QCP_examples/QCP_demos_LLM/`, `QCP_examples/Applications_human/`, etc.) found NO examples that write to `char**` or pointer arrays. The `2DCharPtrArray.c` example only reads from the pointer array (`const char* key=keys[k]`), never writes to it. All array write examples use `IntArray` or `CharArray` (which have full strategy support).

4. **CharPtrArray2 also doesn't support writes**: The `ptr_array2.strategies` file has strategies for `CharPtrArray2`, but these only support reading from the array (strategy id:1). The write-back strategy (id:2) only matches when the written value equals the original value, which is not useful for initializing array elements.

### Contract vs program semantics conflict

The Contract requires:
```c
Ensure ... PtrArray::seg(data, 0, Zlength(output_rows), output_ptrs) *
         PtrArray::undef_seg(data, Zlength(output_rows), string_length(str_l) + 1) *
         paren_rows_heap_1(output_ptrs, output_rows)
```

The program must write row pointers into the `data` array (`data[out_size] = row`) to satisfy this Contract. However, the symexec cannot verify writes to `PtrArray` elements. This is a fundamental tool limitation, not an annotation issue.

### Attempted approaches

1. Custom `ptr_array.strategies` with `store`-based strategies (modeled after `char_array.strategies`) - parsed but strategies never matched
2. Custom `ptr_array.strategies` with `data_at`-based strategies (modeled after `ptr_array2.strategies`) - parsed but strategies never matched
3. Strategy file loaded from C file vs from `ptr_array2_def.h` - no difference
4. Using `PtrArray::full` instead of `PtrArray::seg`/`undef_seg` in invariants - same `Assign Exec fail`
5. Using `CharPtrArray2` with conversion strategy from `PtrArray::undef_full` - type error in conversion

### Why cannot be fixed by annotation/proof

This is a tool-level limitation. The symexec binary does not support `PtrArray` element-level operations. No amount of annotation or proof work can overcome this limitation. The only fix would be to modify the symexec binary to add `PtrArray` strategy support, which is outside the scope of the annotation/proof workflow.

### Related paths
- Annotated C: `QCP_examples/CAV/verify_20260803_23315020223_p001_separate_paren_groups/verify_20260803_23315020223_p001_separate_paren_groups.c`
- Strategy file: `QCP_examples/CAV/verify_20260803_23315020223_p001_separate_paren_groups/ptr_array.strategies`
- Deps: `SeparationLogic/examples/CAV/verify_20260803_23315020223_p001_separate_paren_groups/deps/p001_separate_paren_groups.v`
- Contract uses: `PtrArray::seg`, `PtrArray::undef_seg`, `PtrArray::undef_full`
- Program writes: `data[out_size] = row` (line 150)
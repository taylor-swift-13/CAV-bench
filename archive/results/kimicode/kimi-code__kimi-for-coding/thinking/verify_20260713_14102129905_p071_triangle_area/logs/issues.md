# Verification Issues: p071_triangle_area

## Issue 1: Undeclared external predicate `he_pow_spec`

**Symptom:**
Running `symexec` on the staged C file failed with:
```
fatal error: Use of undeclared identifier `he_pow_spec' in /tmp/symexec_stripped_...c:16:3
Start to symbolic execution on program : /tmp/symexec_stripped_...c
Start to parse function declaration of function he_external_pow
```

**Root cause:**
The contract for `he_external_pow` references `he_pow_spec(x, y, __return)`, but the predicate `he_pow_spec` was not declared as an external Coq symbol. Since `he_external_pow` has no C body (it is only declared), the predicate must be introduced via `/*@ Extern Coq ... */` so that the symbolic executor and the generated Coq goal know its type.

**Fix:**
Added the annotation in the active QCP annotated C file:
```c
/*@ Extern Coq (he_pow_spec : fp64 -> fp64 -> fp64 -> Prop) */
```
This declares `he_pow_spec` as a ternary relation over the SimpleC `double` type (`fp64`), matching the contract `he_pow_spec(x, y, __return)`.

**Verification:**
After the annotation, `symexec` completed successfully and generated empty `VC_Correct` modules (there is no function body, so no proof obligations are produced). The dependency-ordered `coqc` sequence passed:
- `deps/p071_triangle_area.v`
- `p071_triangle_area_goal.v`
- `p071_triangle_area_proof_auto.v`
- `p071_triangle_area_proof_manual.v` (empty, no manual obligations)
- `p071_triangle_area_goal_check.v`

The runner-provided `run_audit.sh` also completed with `[audit] SUCCESS`.

## Notes
- The original executable C and the function contract were preserved; only an external-predicate annotation was added.
- No manual proof obligations were generated because the target is a function declaration without a body.

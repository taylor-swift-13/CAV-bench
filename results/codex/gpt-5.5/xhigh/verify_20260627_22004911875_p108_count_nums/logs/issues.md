# Issues

## qcp-mcp unavailable

- Gate: annotation scratch validation.
- Symptom: `annotation-subagent` could not access `qcp-mcp` or `qcp` in this environment.
- Resolution: subagents performed semantic annotation checking on scratch/proposed patches; main validated accepted annotation changes with official `linux-binary/symexec` on the active QCP mirror.

## Annotation resource loss before `abs`

- Gate: first official symexec after initial annotation.
- Symptom: symexec failed at `w=abs(n[i])` with `cannot find the program variable w ... in assertion`.
- Cause: a full `Assert` was placed after local `int w;` but before `w` was initialized, dropping the local `w` resource.
- Resolution: removed that pre-call full assertion and kept the needed facts in later assertions after `w` was initialized.

## Missing outer facts through digit loop

- Gate: first VC checking round.
- Affected witnesses: `p108_count_nums_entail_wit_6_2`, `p108_count_nums_entail_wit_6_3`.
- Symptom: post-loop VCs lacked `n_size` bounds, `n_size == Zlength(input_l)`, and `count_nums_int_range(input_l)`.
- Resolution: added those facts to the assertion after `abs`, the inner `while` invariant, and the post-loop assertion.

## Remaining notes

- `proof_manual.v` compiles with only Rocq deprecation warnings for `app_length`.
- Active Coq `.tmp` contents and `.aux` files were deleted. Environment-owned busy mount points remain under `logs/.tmp` and could not be deleted from inside the sandbox.

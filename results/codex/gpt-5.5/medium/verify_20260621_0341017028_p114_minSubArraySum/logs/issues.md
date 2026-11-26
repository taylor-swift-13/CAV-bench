# Issues

## Annotation

- Initial symexec failed at the `for` loop with `Lack of assertions in some paths for the loop`.
- Resolution: added a checked loop invariant preserving the input contract facts and `LongArray::full`, and exposing the Kadane loop state:
  - `current == min_suffix_prefix(i, nums_l)`
  - `min == min_subarray_prefix(i, nums_l)`

## Proof

- `goal_check` initially failed because manual witness `proof_of_p114_minSubArraySum_safety_wit_5` and the function-correctness witnesses were not provided by `proof_auto`.
- Resolution: completed seven witness proofs in `p114_minSubArraySum_proof_manual.v`.
- A first scratch proof used `MaxMinLib`, which is outside the runner load path. It was rejected during exact-command compile and replaced with an inline witness-only proof using local assertions.

## References Read

- Repo verify skill: `../skills/verify/SKILL.md`
- QCP skills/docs requested in the prompt, including annotation, VC proving, and final-check docs.
- Active staged spec: `deps/p114_minSubArraySum.v`

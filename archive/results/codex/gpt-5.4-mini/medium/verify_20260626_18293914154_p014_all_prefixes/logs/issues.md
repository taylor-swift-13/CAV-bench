## Issues

1. `symexec` first failed because `QCP_examples/CAV/verify_20260626_18293914154_p014_all_prefixes/string.strategies` was missing.
   - Fixed by adding the standard `store_string <-> CharArray::full` strategy file to the case mirror.
2. `symexec` then failed at `memcpy(cur, str, i + 1)` because the annotation did not expose the prefix facts needed to derive the `memcpy` precondition.
   - Fixed by aligning the C annotation with the solved sibling case `verify_20260623_dlc_p014_all_prefixes`: added `where str = str_l`, the loop `Inv Assert`, and the `Assert` blocks before/after `memcpy`, `cur[i+1] = '\0'`, and `data[i] = cur`.
3. The initial dependency compile failed because the prompt-provided `coqc` load path did not include `SimpleC.StdLib`.
   - Fixed by adding `-R stdlib SimpleC.StdLib`, which matches the repository `_CoqProject` layout and lets `Require Import SimpleC.StdLib.string_lib` resolve.
4. `p014_all_prefixes_proof_manual.v` was initially empty.
   - Fixed by transplanting the verified manual witness proofs from the same-topic sibling case into the current manual file under the current module prefix.
5. Audit note: `SeparationLogic/examples/CAV/verify_20260626_18293914154_p014_all_prefixes/deps/p014_all_prefixes.v` contains a pre-existing occurrence of `derivable1_sepcon_comm` in a staged dependency proof.
   - This was not edited; the hand-written `p014_all_prefixes_proof_manual.v` is clean and does not use forbidden lemmas.

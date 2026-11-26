## Issues

- Symexec initially failed at `memcpy(cur, str, i + 1)` because the annotation lacked the per-call `where bytes = prefix_row_payload_14(str_l, i)` instantiation and the surrounding loop assertions needed to expose the source/destination array facts.
- A second symexec attempt exposed a syntax error in the post-`data[i] = cur` assertion; that block was simplified to match the solved mirror pattern.
- `p014_all_prefixes_proof_manual.v` was initially empty after symexec and had to be populated from the solved older mirror, then trimmed to match this case's generated witness set.
- Audit note: `deps/p014_all_prefixes.v` contains one occurrence of `derivable1_sepcon_comm` in a helper proof. The manual proof itself does not use any forbidden lemma names.

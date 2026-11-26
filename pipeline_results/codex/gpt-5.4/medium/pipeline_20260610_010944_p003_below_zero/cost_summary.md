# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2149.43`
- Total tokens: input_tokens=`1008261`, output_tokens=`10917`, total_tokens=`1019178`, cached_input_tokens=`896384`, reasoning_output_tokens=`2410`
- Approx-only stages (excluded from token total): verify (`verify_20260610_010944v_p003_below_zero`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 190.08 | 647321 | 7054 | 654375 | 578304 | 1886 |
| eval | codex | gpt-5.4 | medium | Success | 152.92 | 360940 | 3863 | 364803 | 318080 | 524 |
| verify | codex | gpt-5.4 | medium | Fail | 1806.43 | — | — | — | — | — |
| **total** |  |  |  |  | **2149.43** | **1008261** | **10917** | **1019178** | **896384** | **2410** |


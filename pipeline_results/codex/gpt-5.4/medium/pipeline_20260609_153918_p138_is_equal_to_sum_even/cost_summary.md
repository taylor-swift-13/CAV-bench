# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `449.74`
- Total tokens: input_tokens=`803612`, output_tokens=`14494`, total_tokens=`818106`, cached_input_tokens=`682496`, reasoning_output_tokens=`6575`
- Approx-only stages (excluded from token total): verify (`verify_20260609_153918v_p138_is_equal_to_sum_even`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 248.91 | 604384 | 9012 | 613396 | 511616 | 4176 |
| eval | codex | gpt-5.4 | medium | Success | 198.41 | 199228 | 5482 | 204710 | 170880 | 2399 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 2.42 | — | — | — | — | — |
| **total** |  |  |  |  | **449.74** | **803612** | **14494** | **818106** | **682496** | **6575** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `225.11`
- Total tokens: input_tokens=`565965`, output_tokens=`9934`, total_tokens=`575899`, cached_input_tokens=`508672`, reasoning_output_tokens=`3553`
- Approx-only stages (excluded from token total): verify (`verify_20260720_202517v_p060_sum_to_n`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 145.14 | 433448 | 6453 | 439901 | 393216 | 2162 |
| eval | codex | gpt-5.4 | medium | Success | 76.59 | 132517 | 3481 | 135998 | 115456 | 1391 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 3.38 | — | — | — | — | — |
| **total** |  |  |  |  | **225.11** | **565965** | **9934** | **575899** | **508672** | **3553** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1265.58`
- Total tokens: input_tokens=`13010049`, output_tokens=`54446`, total_tokens=`13064495`, reasoning_output_tokens=`15507`, cached_input_tokens=`12716288`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 192.51 | 618335 | 9212 | 627547 | 3312 | 561536 |
| eval | codex | gpt-5.4 | medium | Success | 62.35 | 113989 | 2745 | 116734 | 820 | 92544 |
| verify | codex | gpt-5.4 | medium | Fail | 1010.72 | 12277725 | 42489 | 12320214 | 11375 | 12062208 |
| **total** |  |  |  |  | **1265.58** | **13010049** | **54446** | **13064495** | **15507** | **12716288** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1017.07`
- Total tokens: input_tokens=`2177585`, output_tokens=`31170`, total_tokens=`2208755`, cached_input_tokens=`1904512`, reasoning_output_tokens=`8692`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 860.07 | 1977813 | 27701 | 2005514 | 1736192 | 7956 |
| eval | codex | gpt-5.4 | medium | Fail | 157.00 | 199772 | 3469 | 203241 | 168320 | 736 |
| **total** |  |  |  |  | **1017.07** | **2177585** | **31170** | **2208755** | **1904512** | **8692** |


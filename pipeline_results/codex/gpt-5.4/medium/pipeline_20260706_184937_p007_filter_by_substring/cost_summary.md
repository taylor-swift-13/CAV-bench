# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1904.07`
- Total tokens: input_tokens=`6244016`, output_tokens=`83233`, total_tokens=`6327249`, reasoning_output_tokens=`57553`, cached_input_tokens=`5896704`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1683.24 | 5994505 | 72027 | 6066532 | 49024 | 5677184 |
| eval | codex | gpt-5.4 | medium | Fail | 220.83 | 249511 | 11206 | 260717 | 8529 | 219520 |
| **total** |  |  |  |  | **1904.07** | **6244016** | **83233** | **6327249** | **57553** | **5896704** |


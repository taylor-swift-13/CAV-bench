# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `284.45`
- Total tokens: input_tokens=`812858`, output_tokens=`11596`, total_tokens=`824454`, cached_input_tokens=`705408`, reasoning_output_tokens=`4010`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 164.60 | 610445 | 6626 | 617071 | 545152 | 2143 |
| eval | codex | gpt-5.4 | medium | Fail | 119.85 | 202413 | 4970 | 207383 | 160256 | 1867 |
| **total** |  |  |  |  | **284.45** | **812858** | **11596** | **824454** | **705408** | **4010** |


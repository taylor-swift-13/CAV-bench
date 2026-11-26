# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `654.67`
- Total tokens: input_tokens=`1283052`, output_tokens=`30071`, total_tokens=`1313123`, cached_input_tokens=`1162112`, reasoning_output_tokens=`21904`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 492.49 | 1089252 | 22215 | 1111467 | 1000832 | 16603 |
| eval | codex | gpt-5.4 | medium | Fail | 162.18 | 193800 | 7856 | 201656 | 161280 | 5301 |
| **total** |  |  |  |  | **654.67** | **1283052** | **30071** | **1313123** | **1162112** | **21904** |


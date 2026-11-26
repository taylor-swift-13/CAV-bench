# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `633.07`
- Total tokens: input_tokens=`1733173`, output_tokens=`29142`, total_tokens=`1762315`, cached_input_tokens=`1597056`, reasoning_output_tokens=`20892`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 450.48 | 1582655 | 20093 | 1602748 | 1490304 | 14019 |
| eval | codex | gpt-5.4 | medium | Fail | 182.59 | 150518 | 9049 | 159567 | 106752 | 6873 |
| **total** |  |  |  |  | **633.07** | **1733173** | **29142** | **1762315** | **1597056** | **20892** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `585.85`
- Total tokens: input_tokens=`1430134`, output_tokens=`23696`, total_tokens=`1453830`, reasoning_output_tokens=`14781`, cached_input_tokens=`1329920`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 454.41 | 1245610 | 17051 | 1262661 | 10336 | 1166080 |
| eval | codex | gpt-5.4 | medium | Fail | 131.44 | 184524 | 6645 | 191169 | 4445 | 163840 |
| **total** |  |  |  |  | **585.85** | **1430134** | **23696** | **1453830** | **14781** | **1329920** |


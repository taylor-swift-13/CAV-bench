# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1616.08`
- Total tokens: input_tokens=`3672597`, output_tokens=`50084`, total_tokens=`3722681`, cached_input_tokens=`3322240`, reasoning_output_tokens=`17345`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1472.51 | 3492524 | 45485 | 3538009 | 3168512 | 15430 |
| eval | codex | gpt-5.4 | medium | Fail | 143.57 | 180073 | 4599 | 184672 | 153728 | 1915 |
| **total** |  |  |  |  | **1616.08** | **3672597** | **50084** | **3722681** | **3322240** | **17345** |


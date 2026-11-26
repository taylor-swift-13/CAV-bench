# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2322.00`
- Total tokens: input_tokens=`22604731`, output_tokens=`63723`, total_tokens=`22668454`, cached_input_tokens=`22003072`, reasoning_output_tokens=`23926`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 401.70 | 883658 | 12048 | 895706 | 829568 | 5981 |
| eval | codex | gpt-5.4 | medium | Success | 86.24 | 101314 | 2448 | 103762 | 72064 | 650 |
| verify | codex | gpt-5.4 | medium | Fail | 1834.06 | 21619759 | 49227 | 21668986 | 21101440 | 17295 |
| **total** |  |  |  |  | **2322.00** | **22604731** | **63723** | **22668454** | **22003072** | **23926** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `647.28`
- Total tokens: input_tokens=`1023752`, output_tokens=`28695`, total_tokens=`1052447`, cached_input_tokens=`908928`, reasoning_output_tokens=`20770`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 450.82 | 798954 | 20029 | 818983 | 724736 | 14301 |
| eval | codex | gpt-5.4 | medium | Fail | 196.46 | 224798 | 8666 | 233464 | 184192 | 6469 |
| **total** |  |  |  |  | **647.28** | **1023752** | **28695** | **1052447** | **908928** | **20770** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `384.93`
- Total tokens: input_tokens=`1075355`, output_tokens=`12907`, total_tokens=`1088262`, cached_input_tokens=`1004160`, reasoning_output_tokens=`5010`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 279.54 | 924976 | 9520 | 934496 | 872960 | 3961 |
| eval | codex | gpt-5.4 | medium | Fail | 105.39 | 150379 | 3387 | 153766 | 131200 | 1049 |
| **total** |  |  |  |  | **384.93** | **1075355** | **12907** | **1088262** | **1004160** | **5010** |


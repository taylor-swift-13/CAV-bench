# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `225.25`
- Total tokens: input_tokens=`422926`, output_tokens=`9745`, total_tokens=`432671`, cached_input_tokens=`350976`, reasoning_output_tokens=`3170`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 137.58 | 310216 | 6335 | 316551 | 272256 | 2028 |
| eval | codex | gpt-5.4 | medium | Fail | 87.67 | 112710 | 3410 | 116120 | 78720 | 1142 |
| **total** |  |  |  |  | **225.25** | **422926** | **9745** | **432671** | **350976** | **3170** |


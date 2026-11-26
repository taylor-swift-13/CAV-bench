# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `644.61`
- Total tokens: input_tokens=`3194933`, output_tokens=`28395`, total_tokens=`3223328`, cached_input_tokens=`3043072`, reasoning_output_tokens=`18744`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 491.73 | 3005022 | 21062 | 3026084 | 2895616 | 13976 |
| eval | codex | gpt-5.4 | medium | Fail | 152.88 | 189911 | 7333 | 197244 | 147456 | 4768 |
| **total** |  |  |  |  | **644.61** | **3194933** | **28395** | **3223328** | **3043072** | **18744** |


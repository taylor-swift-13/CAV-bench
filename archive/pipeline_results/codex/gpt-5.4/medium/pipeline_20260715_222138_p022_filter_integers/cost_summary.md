# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1701.05`
- Total tokens: input_tokens=`5607870`, output_tokens=`71654`, total_tokens=`5679524`, cached_input_tokens=`4943616`, reasoning_output_tokens=`28457`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1607.26 | 5424322 | 67755 | 5492077 | 4790016 | 27177 |
| eval | codex | gpt-5.4 | medium | Fail | 93.79 | 183548 | 3899 | 187447 | 153600 | 1280 |
| **total** |  |  |  |  | **1701.05** | **5607870** | **71654** | **5679524** | **4943616** | **28457** |


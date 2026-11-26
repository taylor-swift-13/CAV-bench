# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `264.79`
- Total tokens: input_tokens=`580200`, output_tokens=`9635`, total_tokens=`589835`, reasoning_output_tokens=`2952`, cached_input_tokens=`516608`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 178.39 | 468869 | 6661 | 475530 | 2035 | 426112 |
| eval | codex | gpt-5.4 | medium | Fail | 86.40 | 111331 | 2974 | 114305 | 917 | 90496 |
| **total** |  |  |  |  | **264.79** | **580200** | **9635** | **589835** | **2952** | **516608** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `331.20`
- Total tokens: input_tokens=`889509`, output_tokens=`11100`, total_tokens=`900609`, cached_input_tokens=`743296`, reasoning_output_tokens=`4935`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 232.53 | 758067 | 7849 | 765916 | 647808 | 3784 |
| eval | codex | gpt-5.4 | medium | Fail | 98.67 | 131442 | 3251 | 134693 | 95488 | 1151 |
| **total** |  |  |  |  | **331.20** | **889509** | **11100** | **900609** | **743296** | **4935** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1943.47`
- Total tokens: input_tokens=`15949480`, output_tokens=`60964`, total_tokens=`16010444`, cached_input_tokens=`15614976`, reasoning_output_tokens=`27201`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 260.48 | 952897 | 9015 | 961912 | 881152 | 3046 |
| eval | codex | gpt-5.4 | medium | Success | 159.43 | 264272 | 4903 | 269175 | 211456 | 1427 |
| verify | codex | gpt-5.4 | medium | Fail | 1523.56 | 14732311 | 47046 | 14779357 | 14522368 | 22728 |
| **total** |  |  |  |  | **1943.47** | **15949480** | **60964** | **16010444** | **15614976** | **27201** |


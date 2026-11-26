# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `793.39`
- Total tokens: input_tokens=`4889891`, output_tokens=`37232`, total_tokens=`4927123`, reasoning_output_tokens=`18113`, cached_input_tokens=`4552960`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 288.75 | 1080869 | 14281 | 1095150 | 9010 | 995328 |
| eval | codex | gpt-5.4 | medium | Success | 135.05 | 159369 | 6886 | 166255 | 4661 | 135808 |
| verify | codex | gpt-5.4 | medium | Success | 369.59 | 3649653 | 16065 | 3665718 | 4442 | 3421824 |
| **total** |  |  |  |  | **793.39** | **4889891** | **37232** | **4927123** | **18113** | **4552960** |


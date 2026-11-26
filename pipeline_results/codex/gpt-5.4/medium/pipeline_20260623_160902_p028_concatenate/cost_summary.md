# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1308.47`
- Total tokens: input_tokens=`6659221`, output_tokens=`54520`, total_tokens=`6713741`, cached_input_tokens=`6264704`, reasoning_output_tokens=`35653`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1125.50 | 6480713 | 46073 | 6526786 | 6150912 | 30045 |
| eval | codex | gpt-5.4 | medium | Fail | 182.97 | 178508 | 8447 | 186955 | 113792 | 5608 |
| **total** |  |  |  |  | **1308.47** | **6659221** | **54520** | **6713741** | **6264704** | **35653** |


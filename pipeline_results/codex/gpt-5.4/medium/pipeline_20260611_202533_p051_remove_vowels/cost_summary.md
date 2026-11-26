# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1490.25`
- Total tokens: input_tokens=`8086098`, output_tokens=`50377`, total_tokens=`8136475`, cached_input_tokens=`7857920`, reasoning_output_tokens=`25623`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 258.28 | 443515 | 9772 | 453287 | 396928 | 5050 |
| eval | codex | gpt-5.4 | medium | Success | 163.43 | 188245 | 6860 | 195105 | 165376 | 4232 |
| verify | codex | gpt-5.4 | medium | Fail | 1068.54 | 7454338 | 33745 | 7488083 | 7295616 | 16341 |
| **total** |  |  |  |  | **1490.25** | **8086098** | **50377** | **8136475** | **7857920** | **25623** |


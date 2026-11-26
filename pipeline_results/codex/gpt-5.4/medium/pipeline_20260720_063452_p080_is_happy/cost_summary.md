# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1661.39`
- Total tokens: input_tokens=`23406370`, output_tokens=`68751`, total_tokens=`23475121`, reasoning_output_tokens=`22100`, cached_input_tokens=`23013888`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 246.92 | 863127 | 9658 | 872785 | 4174 | 786048 |
| eval | codex | gpt-5.4 | medium | Success | 70.56 | 107956 | 2830 | 110786 | 932 | 68992 |
| verify | codex | gpt-5.4 | medium | Fail | 1343.91 | 22435287 | 56263 | 22491550 | 16994 | 22158848 |
| **total** |  |  |  |  | **1661.39** | **23406370** | **68751** | **23475121** | **22100** | **23013888** |


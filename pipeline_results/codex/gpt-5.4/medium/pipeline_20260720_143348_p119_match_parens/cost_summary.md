# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1229.67`
- Total tokens: input_tokens=`6224675`, output_tokens=`42009`, total_tokens=`6266684`, reasoning_output_tokens=`16978`, cached_input_tokens=`5928832`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 292.82 | 782885 | 9659 | 792544 | 3200 | 731520 |
| eval | codex | gpt-5.4 | medium | Success | 97.41 | 111754 | 2560 | 114314 | 629 | 93568 |
| verify | codex | gpt-5.4 | medium | Fail | 839.44 | 5330036 | 29790 | 5359826 | 13149 | 5103744 |
| **total** |  |  |  |  | **1229.67** | **6224675** | **42009** | **6266684** | **16978** | **5928832** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `334.08`
- Total tokens: input_tokens=`856845`, output_tokens=`15869`, total_tokens=`872714`, reasoning_output_tokens=`6755`, cached_input_tokens=`751488`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 247.32 | 688420 | 12059 | 700479 | 5427 | 621824 |
| eval | codex | gpt-5.4 | medium | Fail | 86.76 | 168425 | 3810 | 172235 | 1328 | 129664 |
| **total** |  |  |  |  | **334.08** | **856845** | **15869** | **872714** | **6755** | **751488** |


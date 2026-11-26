# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1617.67`
- Total tokens: input_tokens=`13352368`, output_tokens=`69748`, total_tokens=`13422116`, reasoning_output_tokens=`31377`, cached_input_tokens=`13032448`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 378.15 | 1088213 | 18487 | 1106700 | 10895 | 1000960 |
| eval | codex | gpt-5.4 | medium | Success | 67.92 | 111682 | 2983 | 114665 | 1114 | 74624 |
| verify | codex | gpt-5.4 | medium | Fail | 1171.60 | 12152473 | 48278 | 12200751 | 19368 | 11956864 |
| **total** |  |  |  |  | **1617.67** | **13352368** | **69748** | **13422116** | **31377** | **13032448** |


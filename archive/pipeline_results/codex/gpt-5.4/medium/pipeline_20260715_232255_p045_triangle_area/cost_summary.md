# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `548.20`
- Total tokens: input_tokens=`1623838`, output_tokens=`21679`, total_tokens=`1645517`, cached_input_tokens=`1369216`, reasoning_output_tokens=`6416`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 339.82 | 920400 | 13346 | 933746 | 771072 | 4388 |
| eval | codex | gpt-5.4 | medium | Success | 85.11 | 193573 | 3285 | 196858 | 157184 | 1007 |
| verify | codex | gpt-5.4 | medium | Fail | 123.27 | 509865 | 5048 | 514913 | 440960 | 1021 |
| **total** |  |  |  |  | **548.20** | **1623838** | **21679** | **1645517** | **1369216** | **6416** |


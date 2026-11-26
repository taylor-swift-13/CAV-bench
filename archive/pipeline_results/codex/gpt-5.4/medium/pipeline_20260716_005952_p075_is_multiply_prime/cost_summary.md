# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `537.68`
- Total tokens: input_tokens=`1791422`, output_tokens=`25010`, total_tokens=`1816432`, cached_input_tokens=`1620480`, reasoning_output_tokens=`10530`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 428.52 | 1584412 | 20299 | 1604711 | 1463296 | 8416 |
| eval | codex | gpt-5.4 | medium | Fail | 109.16 | 207010 | 4711 | 211721 | 157184 | 2114 |
| **total** |  |  |  |  | **537.68** | **1791422** | **25010** | **1816432** | **1620480** | **10530** |


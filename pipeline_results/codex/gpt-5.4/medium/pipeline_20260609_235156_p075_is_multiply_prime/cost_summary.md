# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `483.62`
- Total tokens: input_tokens=`1668574`, output_tokens=`15115`, total_tokens=`1683689`, cached_input_tokens=`1546880`, reasoning_output_tokens=`4335`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 303.13 | 1350405 | 9826 | 1360231 | 1270272 | 2721 |
| eval | codex | gpt-5.4 | medium | Fail | 180.49 | 318169 | 5289 | 323458 | 276608 | 1614 |
| **total** |  |  |  |  | **483.62** | **1668574** | **15115** | **1683689** | **1546880** | **4335** |


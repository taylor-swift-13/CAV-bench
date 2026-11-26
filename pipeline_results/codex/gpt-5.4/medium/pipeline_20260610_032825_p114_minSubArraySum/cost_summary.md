# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `375.49`
- Total tokens: input_tokens=`1062586`, output_tokens=`12524`, total_tokens=`1075110`, cached_input_tokens=`974720`, reasoning_output_tokens=`2560`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 240.37 | 917447 | 8327 | 925774 | 852096 | 912 |
| eval | codex | gpt-5.4 | medium | Fail | 135.12 | 145139 | 4197 | 149336 | 122624 | 1648 |
| **total** |  |  |  |  | **375.49** | **1062586** | **12524** | **1075110** | **974720** | **2560** |


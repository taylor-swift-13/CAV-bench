# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `574.60`
- Total tokens: input_tokens=`1040366`, output_tokens=`28194`, total_tokens=`1068560`, cached_input_tokens=`955136`, reasoning_output_tokens=`20631`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 425.56 | 876647 | 20659 | 897306 | 813184 | 15492 |
| eval | codex | gpt-5.4 | medium | Fail | 149.04 | 163719 | 7535 | 171254 | 141952 | 5139 |
| **total** |  |  |  |  | **574.60** | **1040366** | **28194** | **1068560** | **955136** | **20631** |


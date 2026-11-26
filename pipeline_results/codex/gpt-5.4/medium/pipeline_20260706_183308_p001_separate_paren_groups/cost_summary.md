# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `988.61`
- Total tokens: input_tokens=`1850998`, output_tokens=`42282`, total_tokens=`1893280`, reasoning_output_tokens=`31771`, cached_input_tokens=`1700736`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 789.14 | 1671479 | 32518 | 1703997 | 24255 | 1545984 |
| eval | codex | gpt-5.4 | medium | Fail | 199.47 | 179519 | 9764 | 189283 | 7516 | 154752 |
| **total** |  |  |  |  | **988.61** | **1850998** | **42282** | **1893280** | **31771** | **1700736** |


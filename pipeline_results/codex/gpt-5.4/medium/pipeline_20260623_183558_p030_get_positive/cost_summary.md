# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `4635.71`
- Total tokens: input_tokens=`17950295`, output_tokens=`112513`, total_tokens=`18062808`, cached_input_tokens=`17171712`, reasoning_output_tokens=`61135`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1483.26 | 5585285 | 71364 | 5656649 | 5251072 | 47383 |
| eval | codex | gpt-5.4 | medium | Success | 165.17 | 204595 | 7822 | 212417 | 180224 | 5729 |
| verify | codex | gpt-5.4 | medium | Fail | 2987.28 | 12160415 | 33327 | 12193742 | 11740416 | 8023 |
| **total** |  |  |  |  | **4635.71** | **17950295** | **112513** | **18062808** | **17171712** | **61135** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1514.13`
- Total tokens: input_tokens=`14083139`, output_tokens=`68698`, total_tokens=`14151837`, reasoning_output_tokens=`35146`, cached_input_tokens=`13732608`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 297.95 | 812925 | 13958 | 826883 | 7093 | 752256 |
| eval | codex | gpt-5.4 | medium | Success | 59.84 | 107334 | 2325 | 109659 | 778 | 82304 |
| verify | codex | gpt-5.4 | medium | Fail | 1156.34 | 13162880 | 52415 | 13215295 | 27275 | 12898048 |
| **total** |  |  |  |  | **1514.13** | **14083139** | **68698** | **14151837** | **35146** | **13732608** |


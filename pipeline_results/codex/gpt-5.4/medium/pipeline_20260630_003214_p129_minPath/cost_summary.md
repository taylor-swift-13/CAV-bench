# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1743.11`
- Total tokens: input_tokens=`10085620`, output_tokens=`79782`, total_tokens=`10165402`, cached_input_tokens=`9789184`, reasoning_output_tokens=`47315`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 838.83 | 3655515 | 40480 | 3695995 | 3533312 | 27651 |
| eval | codex | gpt-5.4 | medium | Success | 149.57 | 143081 | 7420 | 150501 | 120576 | 5464 |
| verify | codex | gpt-5.4 | medium | Fail | 754.71 | 6287024 | 31882 | 6318906 | 6135296 | 14200 |
| **total** |  |  |  |  | **1743.11** | **10085620** | **79782** | **10165402** | **9789184** | **47315** |


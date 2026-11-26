# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1094.93`
- Total tokens: input_tokens=`9761729`, output_tokens=`45265`, total_tokens=`9806994`, cached_input_tokens=`9562496`, reasoning_output_tokens=`14081`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 180.85 | 477322 | 8251 | 485573 | 445312 | 3564 |
| eval | codex | gpt-5.4 | medium | Success | 81.55 | 117569 | 3418 | 120987 | 96128 | 1318 |
| verify | codex | gpt-5.4 | medium | Success | 832.53 | 9166838 | 33596 | 9200434 | 9021056 | 9199 |
| **total** |  |  |  |  | **1094.93** | **9761729** | **45265** | **9806994** | **9562496** | **14081** |


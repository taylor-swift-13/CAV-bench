# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2537.60`
- Total tokens: input_tokens=`24343552`, output_tokens=`89794`, total_tokens=`24433346`, cached_input_tokens=`23875200`, reasoning_output_tokens=`46246`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 506.26 | 1528327 | 21999 | 1550326 | 1405312 | 15757 |
| eval | codex | gpt-5.4 | medium | Success | 177.25 | 179786 | 8266 | 188052 | 116352 | 5639 |
| verify | codex | gpt-5.4 | medium | Fail | 1854.09 | 22635439 | 59529 | 22694968 | 22353536 | 24850 |
| **total** |  |  |  |  | **2537.60** | **24343552** | **89794** | **24433346** | **23875200** | **46246** |


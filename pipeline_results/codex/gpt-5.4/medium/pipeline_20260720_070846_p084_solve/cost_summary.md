# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1867.15`
- Total tokens: input_tokens=`21612837`, output_tokens=`73986`, total_tokens=`21686823`, reasoning_output_tokens=`29013`, cached_input_tokens=`21301760`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 191.53 | 425389 | 9465 | 434854 | 4381 | 386816 |
| eval | codex | gpt-5.4 | medium | Success | 64.40 | 106360 | 2575 | 108935 | 1029 | 86912 |
| verify | codex | gpt-5.4 | medium | Fail | 1611.22 | 21081088 | 61946 | 21143034 | 23603 | 20828032 |
| **total** |  |  |  |  | **1867.15** | **21612837** | **73986** | **21686823** | **29013** | **21301760** |


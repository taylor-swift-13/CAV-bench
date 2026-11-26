# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1114.94`
- Total tokens: input_tokens=`5132018`, output_tokens=`36960`, total_tokens=`5168978`, cached_input_tokens=`4824704`, reasoning_output_tokens=`16770`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 190.54 | 483698 | 6795 | 490493 | 439552 | 1803 |
| eval | codex | gpt-5.4 | medium | Success | 129.01 | 272592 | 4273 | 276865 | 242816 | 1433 |
| verify | codex | gpt-5.4 | medium | Fail | 795.39 | 4375728 | 25892 | 4401620 | 4142336 | 13534 |
| **total** |  |  |  |  | **1114.94** | **5132018** | **36960** | **5168978** | **4824704** | **16770** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `316.58`
- Total tokens: input_tokens=`765699`, output_tokens=`13259`, total_tokens=`778958`, cached_input_tokens=`642432`, reasoning_output_tokens=`4934`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 231.28 | 631602 | 9975 | 641577 | 543360 | 4013 |
| eval | codex | gpt-5.4 | medium | Fail | 85.30 | 134097 | 3284 | 137381 | 99072 | 921 |
| **total** |  |  |  |  | **316.58** | **765699** | **13259** | **778958** | **642432** | **4934** |


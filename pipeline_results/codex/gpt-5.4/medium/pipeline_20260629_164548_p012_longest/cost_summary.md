# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1792.22`
- Total tokens: input_tokens=`14421958`, output_tokens=`72676`, total_tokens=`14494634`, cached_input_tokens=`13977856`, reasoning_output_tokens=`34046`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 539.89 | 2382453 | 24865 | 2407318 | 2246400 | 15262 |
| eval | codex | gpt-5.4 | medium | Success | 156.10 | 181435 | 6553 | 187988 | 141440 | 3261 |
| verify | codex | gpt-5.4 | medium | Fail | 1096.23 | 11858070 | 41258 | 11899328 | 11590016 | 15523 |
| **total** |  |  |  |  | **1792.22** | **14421958** | **72676** | **14494634** | **13977856** | **34046** |


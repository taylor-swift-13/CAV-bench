# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1204.01`
- Total tokens: input_tokens=`6454360`, output_tokens=`53819`, total_tokens=`6508179`, cached_input_tokens=`6140672`, reasoning_output_tokens=`23236`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 478.35 | 1177230 | 21515 | 1198745 | 1078528 | 10470 |
| eval | codex | gpt-5.4 | medium | Success | 85.65 | 137761 | 3325 | 141086 | 81152 | 1589 |
| verify | codex | gpt-5.4 | medium | Fail | 640.01 | 5139369 | 28979 | 5168348 | 4980992 | 11177 |
| **total** |  |  |  |  | **1204.01** | **6454360** | **53819** | **6508179** | **6140672** | **23236** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1128.30`
- Total tokens: input_tokens=`7681603`, output_tokens=`43226`, total_tokens=`7724829`, reasoning_output_tokens=`13520`, cached_input_tokens=`7433600`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 399.50 | 1644837 | 15950 | 1660787 | 6034 | 1587968 |
| eval | codex | gpt-5.4 | medium | Success | 137.26 | 114577 | 3225 | 117802 | 1349 | 98176 |
| verify | codex | gpt-5.4 | medium | Fail | 591.54 | 5922189 | 24051 | 5946240 | 6137 | 5747456 |
| **total** |  |  |  |  | **1128.30** | **7681603** | **43226** | **7724829** | **13520** | **7433600** |


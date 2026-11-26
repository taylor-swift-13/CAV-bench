# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1468.10`
- Total tokens: input_tokens=`7680453`, output_tokens=`60158`, total_tokens=`7740611`, cached_input_tokens=`7119744`, reasoning_output_tokens=`24946`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1340.43 | 7503837 | 55274 | 7559111 | 6972672 | 22851 |
| eval | codex | gpt-5.4 | medium | Fail | 127.67 | 176616 | 4884 | 181500 | 147072 | 2095 |
| **total** |  |  |  |  | **1468.10** | **7680453** | **60158** | **7740611** | **7119744** | **24946** |


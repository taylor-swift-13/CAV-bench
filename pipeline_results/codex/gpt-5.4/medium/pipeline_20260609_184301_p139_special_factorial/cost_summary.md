# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1404.96`
- Total tokens: input_tokens=`8280765`, output_tokens=`44259`, total_tokens=`8325024`, cached_input_tokens=`7925376`, reasoning_output_tokens=`13468`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 188.41 | 754989 | 6195 | 761184 | 675072 | 1204 |
| eval | codex | gpt-5.4 | medium | Success | 120.44 | 149769 | 3735 | 153504 | 135936 | 931 |
| verify | codex | gpt-5.4 | medium | Success | 1096.11 | 7376007 | 34329 | 7410336 | 7114368 | 11333 |
| **total** |  |  |  |  | **1404.96** | **8280765** | **44259** | **8325024** | **7925376** | **13468** |


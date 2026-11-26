# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1093.20`
- Total tokens: input_tokens=`7884030`, output_tokens=`47407`, total_tokens=`7931437`, cached_input_tokens=`7660928`, reasoning_output_tokens=`15509`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 205.57 | 720184 | 9000 | 729184 | 669440 | 4327 |
| eval | codex | gpt-5.4 | medium | Success | 66.21 | 109361 | 2564 | 111925 | 94592 | 723 |
| verify | codex | gpt-5.4 | medium | Fail | 821.42 | 7054485 | 35843 | 7090328 | 6896896 | 10459 |
| **total** |  |  |  |  | **1093.20** | **7884030** | **47407** | **7931437** | **7660928** | **15509** |


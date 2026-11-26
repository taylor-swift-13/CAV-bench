# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1061.26`
- Total tokens: input_tokens=`5856827`, output_tokens=`35974`, total_tokens=`5892801`, cached_input_tokens=`5584768`, reasoning_output_tokens=`14334`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 319.59 | 1343815 | 9015 | 1352830 | 1282432 | 3469 |
| eval | codex | gpt-5.4 | medium | Success | 83.87 | 145560 | 2540 | 148100 | 128128 | 303 |
| verify | codex | gpt-5.4 | medium | Fail | 657.80 | 4367452 | 24419 | 4391871 | 4174208 | 10562 |
| **total** |  |  |  |  | **1061.26** | **5856827** | **35974** | **5892801** | **5584768** | **14334** |


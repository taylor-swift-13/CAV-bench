# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `814.30`
- Total tokens: input_tokens=`4577775`, output_tokens=`36628`, total_tokens=`4614403`, reasoning_output_tokens=`16308`, cached_input_tokens=`4324224`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 223.18 | 605490 | 10502 | 615992 | 4763 | 558848 |
| eval | codex | gpt-5.4 | medium | Success | 70.67 | 107846 | 3046 | 110892 | 1486 | 87936 |
| verify | codex | gpt-5.4 | medium | Fail | 520.45 | 3864439 | 23080 | 3887519 | 10059 | 3677440 |
| **total** |  |  |  |  | **814.30** | **4577775** | **36628** | **4614403** | **16308** | **4324224** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2859.38`
- Total tokens: input_tokens=`19392482`, output_tokens=`122523`, total_tokens=`19515005`, cached_input_tokens=`18580608`, reasoning_output_tokens=`70533`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1294.96 | 4218394 | 63477 | 4281871 | 3943296 | 43840 |
| eval | codex | gpt-5.4 | medium | Success | 162.90 | 168977 | 7530 | 176507 | 123520 | 4825 |
| verify | codex | gpt-5.4 | medium | Fail | 1401.52 | 15005111 | 51516 | 15056627 | 14513792 | 21868 |
| **total** |  |  |  |  | **2859.38** | **19392482** | **122523** | **19515005** | **18580608** | **70533** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `885.34`
- Total tokens: input_tokens=`2899857`, output_tokens=`39384`, total_tokens=`2939241`, cached_input_tokens=`2650368`, reasoning_output_tokens=`15346`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 803.74 | 2788682 | 35991 | 2824673 | 2564992 | 14151 |
| eval | codex | gpt-5.4 | medium | Fail | 81.60 | 111175 | 3393 | 114568 | 85376 | 1195 |
| **total** |  |  |  |  | **885.34** | **2899857** | **39384** | **2939241** | **2650368** | **15346** |


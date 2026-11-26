# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1172.90`
- Total tokens: input_tokens=`4266657`, output_tokens=`54622`, total_tokens=`4321279`, cached_input_tokens=`4063744`, reasoning_output_tokens=`37256`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 918.69 | 3920344 | 46286 | 3966630 | 3774080 | 31995 |
| eval | codex | gpt-5.4 | medium | Fail | 254.21 | 346313 | 8336 | 354649 | 289664 | 5261 |
| **total** |  |  |  |  | **1172.90** | **4266657** | **54622** | **4321279** | **4063744** | **37256** |


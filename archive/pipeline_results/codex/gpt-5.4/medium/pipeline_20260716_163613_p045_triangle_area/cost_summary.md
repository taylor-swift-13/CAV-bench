# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `393.53`
- Total tokens: input_tokens=`691589`, output_tokens=`10189`, total_tokens=`701778`, cached_input_tokens=`542592`, reasoning_output_tokens=`3374`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 220.72 | 585042 | 6992 | 592034 | 472576 | 2043 |
| eval | codex | gpt-5.4 | medium | Fail | 172.81 | 106547 | 3197 | 109744 | 70016 | 1331 |
| **total** |  |  |  |  | **393.53** | **691589** | **10189** | **701778** | **542592** | **3374** |


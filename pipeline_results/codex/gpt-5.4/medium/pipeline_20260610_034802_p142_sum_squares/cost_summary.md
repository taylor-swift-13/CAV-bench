# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2148.86`
- Total tokens: input_tokens=`812870`, output_tokens=`12639`, total_tokens=`825509`, cached_input_tokens=`695808`, reasoning_output_tokens=`4536`
- Approx-only stages (excluded from token total): verify (`verify_20260610_034802v_p142_sum_squares`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 208.77 | 596992 | 7744 | 604736 | 523904 | 2451 |
| eval | codex | gpt-5.4 | medium | Success | 132.51 | 215878 | 4895 | 220773 | 171904 | 2085 |
| verify | codex | gpt-5.4 | medium | Fail | 1807.58 | — | — | — | — | — |
| **total** |  |  |  |  | **2148.86** | **812870** | **12639** | **825509** | **695808** | **4536** |


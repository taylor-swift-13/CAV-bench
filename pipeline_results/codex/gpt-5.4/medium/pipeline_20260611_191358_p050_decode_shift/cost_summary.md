# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `4295.06`
- Total tokens: input_tokens=`42535983`, output_tokens=`126459`, total_tokens=`42662442`, cached_input_tokens=`41971328`, reasoning_output_tokens=`46301`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 290.74 | 1132111 | 11676 | 1143787 | 1036800 | 5636 |
| eval | codex | gpt-5.4 | medium | Success | 72.01 | 100617 | 2427 | 103044 | 72576 | 811 |
| verify | codex | gpt-5.4 | medium | Fail | 3932.31 | 41303255 | 112356 | 41415611 | 40861952 | 39854 |
| **total** |  |  |  |  | **4295.06** | **42535983** | **126459** | **42662442** | **41971328** | **46301** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `356.89`
- Total tokens: input_tokens=`961613`, output_tokens=`14988`, total_tokens=`976601`, reasoning_output_tokens=`6041`, cached_input_tokens=`879232`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 265.56 | 775666 | 11519 | 787185 | 5085 | 710784 |
| eval | codex | gpt-5.4 | medium | Fail | 91.33 | 185947 | 3469 | 189416 | 956 | 168448 |
| **total** |  |  |  |  | **356.89** | **961613** | **14988** | **976601** | **6041** | **879232** |


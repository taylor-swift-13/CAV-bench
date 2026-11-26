# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1715.88`
- Total tokens: input_tokens=`7095619`, output_tokens=`77504`, total_tokens=`7173123`, cached_input_tokens=`6510336`, reasoning_output_tokens=`26083`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1608.05 | 6950591 | 72944 | 7023535 | 6384640 | 24184 |
| eval | codex | gpt-5.4 | medium | Fail | 107.83 | 145028 | 4560 | 149588 | 125696 | 1899 |
| **total** |  |  |  |  | **1715.88** | **7095619** | **77504** | **7173123** | **6510336** | **26083** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1179.07`
- Total tokens: input_tokens=`6476108`, output_tokens=`33662`, total_tokens=`6509770`, cached_input_tokens=`6090624`, reasoning_output_tokens=`9619`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 192.78 | 594933 | 6300 | 601233 | 522880 | 1113 |
| eval | codex | gpt-5.4 | medium | Success | 93.04 | 100107 | 2403 | 102510 | 87040 | 428 |
| verify | codex | gpt-5.4 | medium | Success | 893.25 | 5781068 | 24959 | 5806027 | 5480704 | 8078 |
| **total** |  |  |  |  | **1179.07** | **6476108** | **33662** | **6509770** | **6090624** | **9619** |


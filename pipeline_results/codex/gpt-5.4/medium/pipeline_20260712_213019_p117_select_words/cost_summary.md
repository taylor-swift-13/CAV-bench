# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1318.83`
- Total tokens: input_tokens=`8161024`, output_tokens=`59069`, total_tokens=`8220093`, reasoning_output_tokens=`30943`, cached_input_tokens=`7915264`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 403.86 | 1290433 | 19139 | 1309572 | 10779 | 1219968 |
| eval | codex | gpt-5.4 | medium | Success | 77.36 | 108010 | 3406 | 111416 | 1717 | 80256 |
| verify | codex | gpt-5.4 | medium | Fail | 837.61 | 6762581 | 36524 | 6799105 | 18447 | 6615040 |
| **total** |  |  |  |  | **1318.83** | **8161024** | **59069** | **8220093** | **30943** | **7915264** |


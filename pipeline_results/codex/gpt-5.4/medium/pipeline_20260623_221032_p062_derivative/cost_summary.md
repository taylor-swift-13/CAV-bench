# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2231.69`
- Total tokens: input_tokens=`13550331`, output_tokens=`100819`, total_tokens=`13651150`, cached_input_tokens=`13046912`, reasoning_output_tokens=`60800`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1728.05 | 10882578 | 76891 | 10959469 | 10552832 | 48632 |
| eval | codex | gpt-5.4 | medium | Success | 192.50 | 149541 | 9934 | 159475 | 111360 | 7847 |
| verify | codex | gpt-5.4 | medium | Fail | 311.14 | 2518212 | 13994 | 2532206 | 2382720 | 4321 |
| **total** |  |  |  |  | **2231.69** | **13550331** | **100819** | **13651150** | **13046912** | **60800** |


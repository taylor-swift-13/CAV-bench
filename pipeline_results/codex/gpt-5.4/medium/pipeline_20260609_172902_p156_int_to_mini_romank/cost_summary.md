# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1444.53`
- Total tokens: input_tokens=`8693901`, output_tokens=`41172`, total_tokens=`8735073`, cached_input_tokens=`8134912`, reasoning_output_tokens=`11497`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 223.39 | 542536 | 6649 | 549185 | 420736 | 568 |
| eval | codex | gpt-5.4 | medium | Success | 86.20 | 105774 | 2652 | 108426 | 93824 | 434 |
| verify | codex | gpt-5.4 | medium | Fail | 1134.94 | 8045591 | 31871 | 8077462 | 7620352 | 10495 |
| **total** |  |  |  |  | **1444.53** | **8693901** | **41172** | **8735073** | **8134912** | **11497** |


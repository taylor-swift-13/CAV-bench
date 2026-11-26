# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1609.58`
- Total tokens: input_tokens=`6580710`, output_tokens=`77816`, total_tokens=`6658526`, cached_input_tokens=`6321920`, reasoning_output_tokens=`55989`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1383.51 | 6422400 | 66179 | 6488579 | 6192640 | 46827 |
| eval | codex | gpt-5.4 | medium | Fail | 226.07 | 158310 | 11637 | 169947 | 129280 | 9162 |
| **total** |  |  |  |  | **1609.58** | **6580710** | **77816** | **6658526** | **6321920** | **55989** |


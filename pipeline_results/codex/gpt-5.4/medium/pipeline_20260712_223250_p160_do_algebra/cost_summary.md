# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `792.33`
- Total tokens: input_tokens=`2179143`, output_tokens=`32913`, total_tokens=`2212056`, reasoning_output_tokens=`15461`, cached_input_tokens=`1968384`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 710.36 | 2052919 | 29224 | 2082143 | 14166 | 1895808 |
| eval | codex | gpt-5.4 | medium | Fail | 81.97 | 126224 | 3689 | 129913 | 1295 | 72576 |
| **total** |  |  |  |  | **792.33** | **2179143** | **32913** | **2212056** | **15461** | **1968384** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1654.80`
- Total tokens: input_tokens=`10178312`, output_tokens=`70432`, total_tokens=`10248744`, cached_input_tokens=`9792000`, reasoning_output_tokens=`40022`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 548.65 | 1316758 | 24357 | 1341115 | 1182592 | 18219 |
| eval | codex | gpt-5.4 | medium | Success | 149.05 | 172406 | 7273 | 179679 | 128128 | 5112 |
| verify | codex | gpt-5.4 | medium | Fail | 957.10 | 8689148 | 38802 | 8727950 | 8481280 | 16691 |
| **total** |  |  |  |  | **1654.80** | **10178312** | **70432** | **10248744** | **9792000** | **40022** |


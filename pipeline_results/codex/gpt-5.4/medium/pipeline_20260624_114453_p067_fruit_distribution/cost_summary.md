# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `558.39`
- Total tokens: input_tokens=`954822`, output_tokens=`27524`, total_tokens=`982346`, cached_input_tokens=`817792`, reasoning_output_tokens=`18081`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 331.72 | 726569 | 16093 | 742662 | 631424 | 10032 |
| eval | codex | gpt-5.4 | medium | Fail | 226.67 | 228253 | 11431 | 239684 | 186368 | 8049 |
| **total** |  |  |  |  | **558.39** | **954822** | **27524** | **982346** | **817792** | **18081** |


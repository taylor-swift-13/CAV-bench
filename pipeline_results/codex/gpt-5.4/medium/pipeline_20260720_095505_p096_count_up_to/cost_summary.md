# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1198.93`
- Total tokens: input_tokens=`10981903`, output_tokens=`49635`, total_tokens=`11031538`, reasoning_output_tokens=`20746`, cached_input_tokens=`10676224`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 241.46 | 580133 | 10507 | 590640 | 5503 | 528256 |
| eval | codex | gpt-5.4 | medium | Success | 79.94 | 110559 | 3310 | 113869 | 1175 | 94592 |
| verify | codex | gpt-5.4 | medium | Fail | 877.53 | 10291211 | 35818 | 10327029 | 14068 | 10053376 |
| **total** |  |  |  |  | **1198.93** | **10981903** | **49635** | **11031538** | **20746** | **10676224** |


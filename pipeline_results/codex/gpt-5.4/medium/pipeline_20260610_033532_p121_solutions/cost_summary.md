# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `326.76`
- Total tokens: input_tokens=`824743`, output_tokens=`10321`, total_tokens=`835064`, cached_input_tokens=`762496`, reasoning_output_tokens=`2508`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 195.06 | 640605 | 6430 | 647035 | 595712 | 1364 |
| eval | codex | gpt-5.4 | medium | Fail | 131.70 | 184138 | 3891 | 188029 | 166784 | 1144 |
| **total** |  |  |  |  | **326.76** | **824743** | **10321** | **835064** | **762496** | **2508** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `971.56`
- Total tokens: input_tokens=`2641361`, output_tokens=`34507`, total_tokens=`2675868`, cached_input_tokens=`2166784`, reasoning_output_tokens=`11192`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 863.70 | 2538759 | 30716 | 2569475 | 2093952 | 10244 |
| eval | codex | gpt-5.4 | medium | Fail | 107.86 | 102602 | 3791 | 106393 | 72832 | 948 |
| **total** |  |  |  |  | **971.56** | **2641361** | **34507** | **2675868** | **2166784** | **11192** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1272.17`
- Total tokens: input_tokens=`3571700`, output_tokens=`55488`, total_tokens=`3627188`, cached_input_tokens=`3272576`, reasoning_output_tokens=`23549`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1189.11 | 3435055 | 52004 | 3487059 | 3158144 | 22841 |
| eval | codex | gpt-5.4 | medium | Fail | 83.06 | 136645 | 3484 | 140129 | 114432 | 708 |
| **total** |  |  |  |  | **1272.17** | **3571700** | **55488** | **3627188** | **3272576** | **23549** |


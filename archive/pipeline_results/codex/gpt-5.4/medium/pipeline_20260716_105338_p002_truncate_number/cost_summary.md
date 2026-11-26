# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1008.53`
- Total tokens: input_tokens=`2576664`, output_tokens=`39823`, total_tokens=`2616487`, cached_input_tokens=`2319232`, reasoning_output_tokens=`16075`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 915.26 | 2445437 | 36773 | 2482210 | 2204800 | 15162 |
| eval | codex | gpt-5.4 | medium | Fail | 93.27 | 131227 | 3050 | 134277 | 114432 | 913 |
| **total** |  |  |  |  | **1008.53** | **2576664** | **39823** | **2616487** | **2319232** | **16075** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `274.95`
- Total tokens: input_tokens=`696583`, output_tokens=`11675`, total_tokens=`708258`, reasoning_output_tokens=`5018`, cached_input_tokens=`629376`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 192.86 | 566021 | 8763 | 574784 | 3986 | 526208 |
| eval | codex | gpt-5.4 | medium | Fail | 82.09 | 130562 | 2912 | 133474 | 1032 | 103168 |
| **total** |  |  |  |  | **274.95** | **696583** | **11675** | **708258** | **5018** | **629376** |


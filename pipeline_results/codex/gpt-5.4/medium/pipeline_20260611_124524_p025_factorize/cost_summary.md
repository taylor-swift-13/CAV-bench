# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `8426.36`
- Total tokens: input_tokens=`32580627`, output_tokens=`79571`, total_tokens=`32660198`, cached_input_tokens=`32020608`, reasoning_output_tokens=`30791`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 326.29 | 711674 | 11567 | 723241 | 654976 | 6117 |
| eval | codex | gpt-5.4 | medium | Success | 91.94 | 101334 | 2343 | 103677 | 78720 | 573 |
| verify | codex | gpt-5.4 | medium | Success | 8008.13 | 31767619 | 65661 | 31833280 | 31286912 | 24101 |
| **total** |  |  |  |  | **8426.36** | **32580627** | **79571** | **32660198** | **32020608** | **30791** |


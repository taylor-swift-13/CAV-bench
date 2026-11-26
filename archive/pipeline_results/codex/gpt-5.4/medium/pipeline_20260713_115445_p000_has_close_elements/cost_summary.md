# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1521.21`
- Total tokens: input_tokens=`2212997`, output_tokens=`19818`, total_tokens=`2232815`, cached_input_tokens=`2076032`, reasoning_output_tokens=`4976`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1505.35 | 2212997 | 19818 | 2232815 | 2076032 | 4976 |
| eval | codex | gpt-5.4 | medium | Fail | 15.86 | — | — | — | — | — |
| **total** |  |  |  |  | **1521.21** | **2212997** | **19818** | **2232815** | **2076032** | **4976** |


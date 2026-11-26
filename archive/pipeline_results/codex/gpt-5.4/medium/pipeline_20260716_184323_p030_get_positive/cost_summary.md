# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `678.14`
- Total tokens: input_tokens=`2137835`, output_tokens=`29661`, total_tokens=`2167496`, cached_input_tokens=`1892736`, reasoning_output_tokens=`10864`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 607.67 | 2050093 | 26549 | 2076642 | 1829760 | 9995 |
| eval | codex | gpt-5.4 | medium | Fail | 70.47 | 87742 | 3112 | 90854 | 62976 | 869 |
| **total** |  |  |  |  | **678.14** | **2137835** | **29661** | **2167496** | **1892736** | **10864** |


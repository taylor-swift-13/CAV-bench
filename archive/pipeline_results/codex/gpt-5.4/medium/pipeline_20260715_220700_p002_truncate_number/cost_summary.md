# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `877.07`
- Total tokens: input_tokens=`2820348`, output_tokens=`37384`, total_tokens=`2857732`, cached_input_tokens=`2426880`, reasoning_output_tokens=`11573`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 800.23 | 2680729 | 34385 | 2715114 | 2315520 | 10862 |
| eval | codex | gpt-5.4 | medium | Fail | 76.84 | 139619 | 2999 | 142618 | 111360 | 711 |
| **total** |  |  |  |  | **877.07** | **2820348** | **37384** | **2857732** | **2426880** | **11573** |


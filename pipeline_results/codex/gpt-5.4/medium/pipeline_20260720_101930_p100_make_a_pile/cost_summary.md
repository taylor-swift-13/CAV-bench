# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `957.98`
- Total tokens: input_tokens=`11021257`, output_tokens=`37205`, total_tokens=`11058462`, reasoning_output_tokens=`9304`, cached_input_tokens=`10761216`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 149.10 | 479270 | 6664 | 485934 | 2320 | 434304 |
| eval | codex | gpt-5.4 | medium | Success | 64.65 | 104802 | 2110 | 106912 | 670 | 91520 |
| verify | codex | gpt-5.4 | medium | Fail | 744.23 | 10437185 | 28431 | 10465616 | 6314 | 10235392 |
| **total** |  |  |  |  | **957.98** | **11021257** | **37205** | **11058462** | **9304** | **10761216** |


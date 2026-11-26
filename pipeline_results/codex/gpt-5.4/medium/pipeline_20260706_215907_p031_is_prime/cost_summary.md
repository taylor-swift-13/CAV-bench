# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1771.89`
- Total tokens: input_tokens=`14514077`, output_tokens=`67451`, total_tokens=`14581528`, reasoning_output_tokens=`28766`, cached_input_tokens=`14010752`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 478.68 | 2221104 | 21920 | 2243024 | 13215 | 2050176 |
| eval | codex | gpt-5.4 | medium | Success | 128.95 | 209075 | 5845 | 214920 | 3005 | 170880 |
| verify | codex | gpt-5.4 | medium | Success | 1164.26 | 12083898 | 39686 | 12123584 | 12546 | 11789696 |
| **total** |  |  |  |  | **1771.89** | **14514077** | **67451** | **14581528** | **28766** | **14010752** |


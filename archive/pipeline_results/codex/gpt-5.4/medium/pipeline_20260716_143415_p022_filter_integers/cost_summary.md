# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2047.11`
- Total tokens: input_tokens=`11425308`, output_tokens=`70438`, total_tokens=`11495746`, cached_input_tokens=`10828544`, reasoning_output_tokens=`25015`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 886.04 | 1622719 | 28994 | 1651713 | 1247744 | 10323 |
| eval | codex | gpt-5.4 | medium | Success | 158.75 | 113258 | 3818 | 117076 | 85888 | 1635 |
| verify | codex | gpt-5.4 | medium | Fail | 1002.32 | 9689331 | 37626 | 9726957 | 9494912 | 13057 |
| **total** |  |  |  |  | **2047.11** | **11425308** | **70438** | **11495746** | **10828544** | **25015** |


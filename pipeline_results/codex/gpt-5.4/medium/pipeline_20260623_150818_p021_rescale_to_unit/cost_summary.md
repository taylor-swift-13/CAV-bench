# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1843.62`
- Total tokens: input_tokens=`6547193`, output_tokens=`75880`, total_tokens=`6623073`, cached_input_tokens=`6182400`, reasoning_output_tokens=`51694`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1627.28 | 6322201 | 65007 | 6387208 | 5992960 | 43635 |
| eval | codex | gpt-5.4 | medium | Fail | 216.34 | 224992 | 10873 | 235865 | 189440 | 8059 |
| **total** |  |  |  |  | **1843.62** | **6547193** | **75880** | **6623073** | **6182400** | **51694** |


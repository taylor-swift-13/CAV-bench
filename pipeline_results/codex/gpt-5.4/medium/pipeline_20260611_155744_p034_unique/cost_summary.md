# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2142.84`
- Total tokens: input_tokens=`21879198`, output_tokens=`67328`, total_tokens=`21946526`, cached_input_tokens=`21539200`, reasoning_output_tokens=`29323`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 327.36 | 795407 | 12305 | 807712 | 744192 | 6289 |
| eval | codex | gpt-5.4 | medium | Success | 81.03 | 123548 | 2518 | 126066 | 93440 | 711 |
| verify | codex | gpt-5.4 | medium | Fail | 1734.45 | 20960243 | 52505 | 21012748 | 20701568 | 22323 |
| **total** |  |  |  |  | **2142.84** | **21879198** | **67328** | **21946526** | **21539200** | **29323** |


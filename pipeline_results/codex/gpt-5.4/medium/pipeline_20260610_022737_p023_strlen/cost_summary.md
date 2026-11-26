# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `317.05`
- Total tokens: input_tokens=`921404`, output_tokens=`10372`, total_tokens=`931776`, cached_input_tokens=`825472`, reasoning_output_tokens=`2739`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 159.77 | 557859 | 5253 | 563112 | 498048 | 1433 |
| eval | codex | gpt-5.4 | medium | Fail | 157.28 | 363545 | 5119 | 368664 | 327424 | 1306 |
| **total** |  |  |  |  | **317.05** | **921404** | **10372** | **931776** | **825472** | **2739** |


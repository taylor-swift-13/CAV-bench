# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2258.82`
- Total tokens: input_tokens=`12106907`, output_tokens=`103229`, total_tokens=`12210136`, cached_input_tokens=`11566848`, reasoning_output_tokens=`60931`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1042.97 | 2700897 | 52148 | 2753045 | 2357760 | 34616 |
| eval | codex | gpt-5.4 | medium | Success | 192.15 | 145766 | 7847 | 153613 | 116992 | 5601 |
| verify | codex | gpt-5.4 | medium | Fail | 1023.70 | 9260244 | 43234 | 9303478 | 9092096 | 20714 |
| **total** |  |  |  |  | **2258.82** | **12106907** | **103229** | **12210136** | **11566848** | **60931** |


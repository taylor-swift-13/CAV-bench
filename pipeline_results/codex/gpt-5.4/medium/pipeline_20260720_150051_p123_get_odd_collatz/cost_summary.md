# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1897.40`
- Total tokens: input_tokens=`14635564`, output_tokens=`68531`, total_tokens=`14704095`, reasoning_output_tokens=`30783`, cached_input_tokens=`14261376`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 349.82 | 962498 | 13217 | 975715 | 7502 | 850816 |
| eval | codex | gpt-5.4 | medium | Success | 117.34 | 134585 | 3384 | 137969 | 1451 | 98560 |
| verify | codex | gpt-5.4 | medium | Fail | 1430.24 | 13538481 | 51930 | 13590411 | 21830 | 13312000 |
| **total** |  |  |  |  | **1897.40** | **14635564** | **68531** | **14704095** | **30783** | **14261376** |


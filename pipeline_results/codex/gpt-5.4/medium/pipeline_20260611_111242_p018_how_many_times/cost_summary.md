# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2719.41`
- Total tokens: input_tokens=`36735694`, output_tokens=`77449`, total_tokens=`36813143`, cached_input_tokens=`36379776`, reasoning_output_tokens=`29594`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 227.86 | 509587 | 8921 | 518508 | 459776 | 3588 |
| eval | codex | gpt-5.4 | medium | Success | 72.57 | 79988 | 2533 | 82521 | 64512 | 848 |
| verify | codex | gpt-5.4 | medium | Fail | 2418.98 | 36146119 | 65995 | 36212114 | 35855488 | 25158 |
| **total** |  |  |  |  | **2719.41** | **36735694** | **77449** | **36813143** | **36379776** | **29594** |


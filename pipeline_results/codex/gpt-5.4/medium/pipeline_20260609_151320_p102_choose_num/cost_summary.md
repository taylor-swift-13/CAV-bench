# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1424.25`
- Total tokens: input_tokens=`6559159`, output_tokens=`42197`, total_tokens=`6601356`, cached_input_tokens=`6228864`, reasoning_output_tokens=`17657`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 344.55 | 692086 | 12339 | 704425 | 599040 | 6866 |
| eval | codex | gpt-5.4 | medium | Success | 203.30 | 210872 | 7172 | 218044 | 194432 | 3483 |
| verify | codex | gpt-5.4 | medium | Success | 876.40 | 5656201 | 22686 | 5678887 | 5435392 | 7308 |
| **total** |  |  |  |  | **1424.25** | **6559159** | **42197** | **6601356** | **6228864** | **17657** |


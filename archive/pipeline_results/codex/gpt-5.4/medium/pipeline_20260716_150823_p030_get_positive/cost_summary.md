# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `3206.32`
- Total tokens: input_tokens=`28031163`, output_tokens=`91050`, total_tokens=`28122213`, cached_input_tokens=`27411456`, reasoning_output_tokens=`32199`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1090.24 | 3005885 | 34207 | 3040092 | 2724736 | 12425 |
| eval | codex | gpt-5.4 | medium | Success | 127.75 | 114111 | 2813 | 116924 | 78720 | 1245 |
| verify | codex | gpt-5.4 | medium | Fail | 1988.33 | 24911167 | 54030 | 24965197 | 24608000 | 18529 |
| **total** |  |  |  |  | **3206.32** | **28031163** | **91050** | **28122213** | **27411456** | **32199** |


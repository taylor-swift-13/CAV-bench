# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2466.33`
- Total tokens: input_tokens=`28958743`, output_tokens=`98324`, total_tokens=`29057067`, reasoning_output_tokens=`36915`, cached_input_tokens=`28412928`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 286.64 | 964927 | 12193 | 977120 | 6391 | 860800 |
| eval | codex | gpt-5.4 | medium | Success | 63.09 | 86090 | 2597 | 88687 | 898 | 66560 |
| verify | codex | gpt-5.4 | medium | Fail | 2116.60 | 27907726 | 83534 | 27991260 | 29626 | 27485568 |
| **total** |  |  |  |  | **2466.33** | **28958743** | **98324** | **29057067** | **36915** | **28412928** |


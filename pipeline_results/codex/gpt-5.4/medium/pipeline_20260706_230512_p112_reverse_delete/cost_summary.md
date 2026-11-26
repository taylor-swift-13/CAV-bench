# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2014.05`
- Total tokens: input_tokens=`16440774`, output_tokens=`93434`, total_tokens=`16534208`, reasoning_output_tokens=`54775`, cached_input_tokens=`16043008`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 726.60 | 1946849 | 37206 | 1984055 | 28662 | 1803648 |
| eval | codex | gpt-5.4 | medium | Success | 166.13 | 243115 | 8427 | 251542 | 5828 | 217984 |
| verify | codex | gpt-5.4 | medium | Fail | 1121.32 | 14250810 | 47801 | 14298611 | 20285 | 14021376 |
| **total** |  |  |  |  | **2014.05** | **16440774** | **93434** | **16534208** | **54775** | **16043008** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2051.29`
- Total tokens: input_tokens=`19304950`, output_tokens=`83619`, total_tokens=`19388569`, cached_input_tokens=`19001984`, reasoning_output_tokens=`38411`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 457.81 | 1054913 | 18599 | 1073512 | 991744 | 12227 |
| eval | codex | gpt-5.4 | medium | Success | 132.87 | 140607 | 6697 | 147304 | 124672 | 4199 |
| verify | codex | gpt-5.4 | medium | Fail | 1460.61 | 18109430 | 58323 | 18167753 | 17885568 | 21985 |
| **total** |  |  |  |  | **2051.29** | **19304950** | **83619** | **19388569** | **19001984** | **38411** |


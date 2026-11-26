# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1220.77`
- Total tokens: input_tokens=`7656148`, output_tokens=`52760`, total_tokens=`7708908`, cached_input_tokens=`7311360`, reasoning_output_tokens=`20138`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 518.18 | 1680317 | 21673 | 1701990 | 1499648 | 8444 |
| eval | codex | gpt-5.4 | medium | Success | 92.71 | 171097 | 3981 | 175078 | 138368 | 1532 |
| verify | codex | gpt-5.4 | medium | Fail | 609.88 | 5804734 | 27106 | 5831840 | 5673344 | 10162 |
| **total** |  |  |  |  | **1220.77** | **7656148** | **52760** | **7708908** | **7311360** | **20138** |


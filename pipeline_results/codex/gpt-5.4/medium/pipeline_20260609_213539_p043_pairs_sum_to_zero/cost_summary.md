# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2019.17`
- Total tokens: input_tokens=`11517375`, output_tokens=`57040`, total_tokens=`11574415`, cached_input_tokens=`11243392`, reasoning_output_tokens=`18912`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 200.64 | 684831 | 6149 | 690980 | 597248 | 1304 |
| eval | codex | gpt-5.4 | medium | Success | 117.70 | 123033 | 3386 | 126419 | 98688 | 821 |
| verify | codex | gpt-5.4 | medium | Fail | 1700.83 | 10709511 | 47505 | 10757016 | 10547456 | 16787 |
| **total** |  |  |  |  | **2019.17** | **11517375** | **57040** | **11574415** | **11243392** | **18912** |


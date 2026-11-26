# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1643.27`
- Total tokens: input_tokens=`17542205`, output_tokens=`51406`, total_tokens=`17593611`, cached_input_tokens=`17218560`, reasoning_output_tokens=`22782`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 369.52 | 1073811 | 12973 | 1086784 | 1013376 | 5788 |
| eval | codex | gpt-5.4 | medium | Success | 98.27 | 131086 | 3332 | 134418 | 112384 | 952 |
| verify | codex | gpt-5.4 | medium | Fail | 1175.48 | 16337308 | 35101 | 16372409 | 16092800 | 16042 |
| **total** |  |  |  |  | **1643.27** | **17542205** | **51406** | **17593611** | **17218560** | **22782** |


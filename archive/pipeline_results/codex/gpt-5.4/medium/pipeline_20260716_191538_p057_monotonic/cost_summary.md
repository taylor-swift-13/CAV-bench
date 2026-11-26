# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1502.44`
- Total tokens: input_tokens=`5085904`, output_tokens=`58107`, total_tokens=`5144011`, cached_input_tokens=`4600960`, reasoning_output_tokens=`21648`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 843.93 | 2482702 | 33624 | 2516326 | 2203648 | 12035 |
| eval | codex | gpt-5.4 | medium | Success | 114.30 | 118034 | 3329 | 121363 | 98688 | 1409 |
| verify | codex | gpt-5.4 | medium | Fail | 544.21 | 2485168 | 21154 | 2506322 | 2298624 | 8204 |
| **total** |  |  |  |  | **1502.44** | **5085904** | **58107** | **5144011** | **4600960** | **21648** |


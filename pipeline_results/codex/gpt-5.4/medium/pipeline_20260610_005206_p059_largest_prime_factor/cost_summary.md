# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `353.70`
- Total tokens: input_tokens=`968350`, output_tokens=`12534`, total_tokens=`980884`, cached_input_tokens=`864640`, reasoning_output_tokens=`4954`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 188.19 | 647829 | 6831 | 654660 | 577664 | 2806 |
| eval | codex | gpt-5.4 | medium | Fail | 165.51 | 320521 | 5703 | 326224 | 286976 | 2148 |
| **total** |  |  |  |  | **353.70** | **968350** | **12534** | **980884** | **864640** | **4954** |


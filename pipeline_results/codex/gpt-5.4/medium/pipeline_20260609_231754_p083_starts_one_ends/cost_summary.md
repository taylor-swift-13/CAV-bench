# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2022.16`
- Total tokens: input_tokens=`12353290`, output_tokens=`55587`, total_tokens=`12408877`, cached_input_tokens=`12059008`, reasoning_output_tokens=`12860`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 234.18 | 806482 | 7429 | 813911 | 706176 | 1969 |
| eval | codex | gpt-5.4 | medium | Success | 86.22 | 134153 | 2739 | 136892 | 113792 | 579 |
| verify | codex | gpt-5.4 | medium | Success | 1701.76 | 11412655 | 45419 | 11458074 | 11239040 | 10312 |
| **total** |  |  |  |  | **2022.16** | **12353290** | **55587** | **12408877** | **12059008** | **12860** |


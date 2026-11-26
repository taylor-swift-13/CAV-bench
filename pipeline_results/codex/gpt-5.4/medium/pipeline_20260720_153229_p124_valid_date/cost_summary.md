# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1153.24`
- Total tokens: input_tokens=`4494585`, output_tokens=`33046`, total_tokens=`4527631`, reasoning_output_tokens=`11483`, cached_input_tokens=`4199040`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 326.61 | 457872 | 10277 | 468149 | 5750 | 373888 |
| eval | codex | gpt-5.4 | medium | Success | 99.11 | 84838 | 2176 | 87014 | 613 | 68608 |
| verify | codex | gpt-5.4 | medium | Fail | 727.52 | 3951875 | 20593 | 3972468 | 5120 | 3756544 |
| **total** |  |  |  |  | **1153.24** | **4494585** | **33046** | **4527631** | **11483** | **4199040** |


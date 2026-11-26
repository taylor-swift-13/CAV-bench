# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1244.04`
- Total tokens: input_tokens=`8779429`, output_tokens=`58265`, total_tokens=`8837694`, reasoning_output_tokens=`25145`, cached_input_tokens=`8161408`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 284.91 | 521321 | 14168 | 535489 | 8114 | 461056 |
| eval | codex | gpt-5.4 | medium | Success | 68.01 | 141038 | 2614 | 143652 | 782 | 117504 |
| verify | codex | gpt-5.4 | medium | Fail | 891.12 | 8117070 | 41483 | 8158553 | 16249 | 7582848 |
| **total** |  |  |  |  | **1244.04** | **8779429** | **58265** | **8837694** | **25145** | **8161408** |


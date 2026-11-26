# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1447.60`
- Total tokens: input_tokens=`4534968`, output_tokens=`67216`, total_tokens=`4602184`, cached_input_tokens=`4141568`, reasoning_output_tokens=`47871`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1234.59 | 4357295 | 56938 | 4414233 | 3988352 | 40030 |
| eval | codex | gpt-5.4 | medium | Fail | 213.01 | 177673 | 10278 | 187951 | 153216 | 7841 |
| **total** |  |  |  |  | **1447.60** | **4534968** | **67216** | **4602184** | **4141568** | **47871** |


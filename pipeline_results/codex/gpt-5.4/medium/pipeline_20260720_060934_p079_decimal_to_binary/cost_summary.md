# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1517.44`
- Total tokens: input_tokens=`12798909`, output_tokens=`58938`, total_tokens=`12857847`, reasoning_output_tokens=`25410`, cached_input_tokens=`12452992`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 242.90 | 756587 | 10622 | 767209 | 5871 | 657408 |
| eval | codex | gpt-5.4 | medium | Success | 69.81 | 132274 | 2978 | 135252 | 693 | 111360 |
| verify | codex | gpt-5.4 | medium | Fail | 1204.73 | 11910048 | 45338 | 11955386 | 18846 | 11684224 |
| **total** |  |  |  |  | **1517.44** | **12798909** | **58938** | **12857847** | **25410** | **12452992** |


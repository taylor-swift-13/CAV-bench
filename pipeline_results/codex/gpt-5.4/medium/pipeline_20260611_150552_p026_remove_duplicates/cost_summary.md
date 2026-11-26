# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2290.50`
- Total tokens: input_tokens=`19183367`, output_tokens=`67119`, total_tokens=`19250486`, cached_input_tokens=`18812032`, reasoning_output_tokens=`25885`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 368.90 | 951480 | 14660 | 966140 | 890496 | 7616 |
| eval | codex | gpt-5.4 | medium | Success | 100.59 | 154511 | 2944 | 157455 | 134784 | 616 |
| verify | codex | gpt-5.4 | medium | Success | 1821.01 | 18077376 | 49515 | 18126891 | 17786752 | 17653 |
| **total** |  |  |  |  | **2290.50** | **19183367** | **67119** | **19250486** | **18812032** | **25885** |


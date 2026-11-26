# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2840.59`
- Total tokens: input_tokens=`17325169`, output_tokens=`66213`, total_tokens=`17391382`, cached_input_tokens=`16977280`, reasoning_output_tokens=`30354`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 427.66 | 933902 | 17205 | 951107 | 821248 | 9098 |
| eval | codex | gpt-5.4 | medium | Success | 67.71 | 103515 | 2375 | 105890 | 86912 | 886 |
| verify | codex | gpt-5.4 | medium | Fail | 2345.22 | 16287752 | 46633 | 16334385 | 16069120 | 20370 |
| **total** |  |  |  |  | **2840.59** | **17325169** | **66213** | **17391382** | **16977280** | **30354** |


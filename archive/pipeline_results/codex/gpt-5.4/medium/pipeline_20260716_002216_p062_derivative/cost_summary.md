# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1114.16`
- Total tokens: input_tokens=`4707854`, output_tokens=`43806`, total_tokens=`4751660`, cached_input_tokens=`4449536`, reasoning_output_tokens=`19162`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1027.70 | 4504143 | 39873 | 4544016 | 4268288 | 18099 |
| eval | codex | gpt-5.4 | medium | Fail | 86.46 | 203711 | 3933 | 207644 | 181248 | 1063 |
| **total** |  |  |  |  | **1114.16** | **4707854** | **43806** | **4751660** | **4449536** | **19162** |


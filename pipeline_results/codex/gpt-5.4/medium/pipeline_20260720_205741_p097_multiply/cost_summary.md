# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `359.04`
- Total tokens: input_tokens=`1104375`, output_tokens=`15725`, total_tokens=`1120100`, cached_input_tokens=`984576`, reasoning_output_tokens=`4791`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 275.52 | 971515 | 11893 | 983408 | 872704 | 2830 |
| eval | codex | gpt-5.4 | medium | Fail | 83.52 | 132860 | 3832 | 136692 | 111872 | 1961 |
| **total** |  |  |  |  | **359.04** | **1104375** | **15725** | **1120100** | **984576** | **4791** |


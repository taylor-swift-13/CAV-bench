# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `1734.61`
- Total tokens: input_tokens=`6076398`, output_tokens=`61220`, total_tokens=`6137618`, cached_input_tokens=`5558272`, reasoning_output_tokens=`23172`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 1573.42 | 5927095 | 58053 | 5985148 | 5460224 | 22473 |
| eval | codex | gpt-5.4 | medium | Fail | 161.19 | 149303 | 3167 | 152470 | 98048 | 699 |
| **total** |  |  |  |  | **1734.61** | **6076398** | **61220** | **6137618** | **5558272** | **23172** |


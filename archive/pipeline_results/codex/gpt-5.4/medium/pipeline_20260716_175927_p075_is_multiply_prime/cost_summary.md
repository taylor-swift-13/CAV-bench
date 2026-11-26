# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `935.55`
- Total tokens: input_tokens=`2177158`, output_tokens=`31090`, total_tokens=`2208248`, cached_input_tokens=`1961472`, reasoning_output_tokens=`11464`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 781.64 | 2004815 | 26180 | 2030995 | 1829248 | 9283 |
| eval | codex | gpt-5.4 | medium | Fail | 153.91 | 172343 | 4910 | 177253 | 132224 | 2181 |
| **total** |  |  |  |  | **935.55** | **2177158** | **31090** | **2208248** | **1961472** | **11464** |


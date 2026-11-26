# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `354.84`
- Total tokens: input_tokens=`724210`, output_tokens=`12229`, total_tokens=`736439`, cached_input_tokens=`597376`, reasoning_output_tokens=`4177`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 232.82 | 572857 | 8314 | 581171 | 468096 | 3250 |
| eval | codex | gpt-5.4 | medium | Fail | 122.02 | 151353 | 3915 | 155268 | 129280 | 927 |
| **total** |  |  |  |  | **354.84** | **724210** | **12229** | **736439** | **597376** | **4177** |


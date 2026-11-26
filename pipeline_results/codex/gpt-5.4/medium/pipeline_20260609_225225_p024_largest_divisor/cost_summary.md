# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `299.51`
- Total tokens: input_tokens=`786183`, output_tokens=`9998`, total_tokens=`796181`, cached_input_tokens=`658816`, reasoning_output_tokens=`3074`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 168.70 | 549596 | 5466 | 555062 | 451200 | 1271 |
| eval | codex | gpt-5.4 | medium | Fail | 130.81 | 236587 | 4532 | 241119 | 207616 | 1803 |
| **total** |  |  |  |  | **299.51** | **786183** | **9998** | **796181** | **658816** | **3074** |


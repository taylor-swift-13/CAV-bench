# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `315.24`
- Total tokens: input_tokens=`751348`, output_tokens=`10768`, total_tokens=`762116`, cached_input_tokens=`692096`, reasoning_output_tokens=`2825`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 209.92 | 641161 | 7122 | 648283 | 598400 | 1607 |
| eval | codex | gpt-5.4 | medium | Fail | 105.32 | 110187 | 3646 | 113833 | 93696 | 1218 |
| **total** |  |  |  |  | **315.24** | **751348** | **10768** | **762116** | **692096** | **2825** |


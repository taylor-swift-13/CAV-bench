# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2253.19`
- Total tokens: input_tokens=`17949838`, output_tokens=`52514`, total_tokens=`18002352`, cached_input_tokens=`17542016`, reasoning_output_tokens=`21119`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 242.89 | 540463 | 9485 | 549948 | 495488 | 5222 |
| eval | codex | gpt-5.4 | medium | Success | 97.92 | 101301 | 3235 | 104536 | 84864 | 1383 |
| verify | codex | gpt-5.4 | medium | Success | 1912.38 | 17308074 | 39794 | 17347868 | 16961664 | 14514 |
| **total** |  |  |  |  | **2253.19** | **17949838** | **52514** | **18002352** | **17542016** | **21119** |


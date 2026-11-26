# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2386.04`
- Total tokens: input_tokens=`10290155`, output_tokens=`73026`, total_tokens=`10363181`, cached_input_tokens=`9573632`, reasoning_output_tokens=`40752`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 475.67 | 1400950 | 20820 | 1421770 | 1264768 | 11638 |
| eval | codex | gpt-5.4 | medium | Success | 162.14 | 165347 | 8139 | 173486 | 149120 | 6060 |
| verify | codex | gpt-5.4 | medium | Fail | 1748.23 | 8723858 | 44067 | 8767925 | 8159744 | 23054 |
| **total** |  |  |  |  | **2386.04** | **10290155** | **73026** | **10363181** | **9573632** | **40752** |


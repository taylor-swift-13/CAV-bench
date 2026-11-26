# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `980.89`
- Total tokens: input_tokens=`4926003`, output_tokens=`26629`, total_tokens=`4952632`, cached_input_tokens=`4599168`, reasoning_output_tokens=`6343`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 215.16 | 561818 | 6206 | 568024 | 491392 | 1034 |
| eval | codex | gpt-5.4 | medium | Success | 120.39 | 124523 | 2937 | 127460 | 93568 | 636 |
| verify | codex | gpt-5.4 | medium | Success | 645.34 | 4239662 | 17486 | 4257148 | 4014208 | 4673 |
| **total** |  |  |  |  | **980.89** | **4926003** | **26629** | **4952632** | **4599168** | **6343** |


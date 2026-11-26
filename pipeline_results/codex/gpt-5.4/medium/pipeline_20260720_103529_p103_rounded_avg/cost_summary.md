# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1697.52`
- Total tokens: input_tokens=`900395`, output_tokens=`12674`, total_tokens=`913069`, reasoning_output_tokens=`5574`, cached_input_tokens=`824704`
- Approx-only stages (excluded from token total): verify (`verify_20260720_103529v_p103_rounded_avg`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 256.77 | 793737 | 10088 | 803825 | 4533 | 737280 |
| eval | codex | gpt-5.4 | medium | Success | 94.33 | 106658 | 2586 | 109244 | 1041 | 87424 |
| verify | codex | gpt-5.4 | medium | Fail | 1346.42 | — | — | — | — | — |
| **total** |  |  |  |  | **1697.52** | **900395** | **12674** | **913069** | **5574** | **824704** |


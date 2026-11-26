# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `271.22`
- Total tokens: input_tokens=`836166`, output_tokens=`9828`, total_tokens=`845994`, cached_input_tokens=`715904`, reasoning_output_tokens=`2530`
- Approx-only stages (excluded from token total): verify (`verify_20260715_233203v_p053_add`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 166.57 | 674025 | 6610 | 680635 | 621568 | 1660 |
| eval | codex | gpt-5.4 | medium | Success | 101.81 | 162141 | 3218 | 165359 | 94336 | 870 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 2.84 | — | — | — | — | — |
| **total** |  |  |  |  | **271.22** | **836166** | **9828** | **845994** | **715904** | **2530** |


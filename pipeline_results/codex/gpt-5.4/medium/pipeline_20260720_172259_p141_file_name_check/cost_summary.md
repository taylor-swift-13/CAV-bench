# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1077.70`
- Total tokens: input_tokens=`9374318`, output_tokens=`45166`, total_tokens=`9419484`, reasoning_output_tokens=`16422`, cached_input_tokens=`9000064`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 279.37 | 902607 | 13225 | 915832 | 6886 | 789376 |
| eval | codex | gpt-5.4 | medium | Success | 75.59 | 138102 | 3180 | 141282 | 898 | 118016 |
| verify | codex | gpt-5.4 | medium | Fail | 722.74 | 8333609 | 28761 | 8362370 | 8638 | 8092672 |
| **total** |  |  |  |  | **1077.70** | **9374318** | **45166** | **9419484** | **16422** | **9000064** |


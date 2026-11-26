# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `377.78`
- Total tokens: input_tokens=`882242`, output_tokens=`9566`, total_tokens=`891808`, cached_input_tokens=`712192`, reasoning_output_tokens=`1915`
- Approx-only stages (excluded from token total): verify (`verify_20260609_165843v_p134_check_if_last_char_is_a_letter`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 236.20 | 653313 | 6166 | 659479 | 522624 | 1297 |
| eval | codex | gpt-5.4 | medium | Success | 138.60 | 228929 | 3400 | 232329 | 189568 | 618 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 2.98 | — | — | — | — | — |
| **total** |  |  |  |  | **377.78** | **882242** | **9566** | **891808** | **712192** | **1915** |


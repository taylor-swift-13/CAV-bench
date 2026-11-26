# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `420.34`
- Total tokens: input_tokens=`996430`, output_tokens=`14608`, total_tokens=`1011038`, cached_input_tokens=`891520`, reasoning_output_tokens=`7050`
- Approx-only stages (excluded from token total): verify (`verify_20260609_132843v_p053_add`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 232.25 | 770265 | 8488 | 778753 | 702848 | 4262 |
| eval | codex | gpt-5.4 | medium | Success | 185.14 | 226165 | 6120 | 232285 | 188672 | 2788 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 2.95 | — | — | — | — | — |
| **total** |  |  |  |  | **420.34** | **996430** | **14608** | **1011038** | **891520** | **7050** |


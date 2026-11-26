# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `36340.00`
- Total tokens: input_tokens=`801942`, output_tokens=`15257`, total_tokens=`817199`, cached_input_tokens=`702464`, reasoning_output_tokens=`6693`
- Approx-only stages (excluded from token total): verify (`verify_20260611_010701v_p017_parse_music`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 281.87 | 664637 | 12254 | 676891 | 585472 | 5834 |
| eval | codex | gpt-5.4 | medium | Success | 83.62 | 137305 | 3003 | 140308 | 116992 | 859 |
| verify | codex | gpt-5.4 | medium | Fail | 35974.51 | — | — | — | — | — |
| **total** |  |  |  |  | **36340.00** | **801942** | **15257** | **817199** | **702464** | **6693** |


# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `243.34`
- Total tokens: input_tokens=`587938`, output_tokens=`10492`, total_tokens=`598430`, cached_input_tokens=`510080`, reasoning_output_tokens=`3443`
- Approx-only stages (excluded from token total): verify (`verify_20260720_201553v_p053_add`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 167.92 | 455921 | 7510 | 463431 | 395136 | 2433 |
| eval | codex | gpt-5.4 | medium | Success | 71.83 | 132017 | 2982 | 134999 | 114944 | 1010 |
| verify | deterministic-fast-path | gpt-5.4 | medium | Success | 3.59 | — | — | — | — | — |
| **total** |  |  |  |  | **243.34** | **587938** | **10492** | **598430** | **510080** | **3443** |


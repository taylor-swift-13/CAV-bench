# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2187.04`
- Total tokens: input_tokens=`855461`, output_tokens=`12734`, total_tokens=`868195`, cached_input_tokens=`790912`, reasoning_output_tokens=`3720`
- Approx-only stages (excluded from token total): verify (`verify_20260610_000035v_p077_iscuber`)

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 280.86 | 734374 | 9794 | 744168 | 683008 | 3150 |
| eval | codex | gpt-5.4 | medium | Success | 97.05 | 121087 | 2940 | 124027 | 107904 | 570 |
| verify | codex | gpt-5.4 | medium | Fail | 1809.13 | — | — | — | — | — |
| **total** |  |  |  |  | **2187.04** | **855461** | **12734** | **868195** | **790912** | **3720** |


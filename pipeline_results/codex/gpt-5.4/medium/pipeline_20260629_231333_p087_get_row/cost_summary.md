# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `3537.10`
- Total tokens: input_tokens=`33678129`, output_tokens=`143583`, total_tokens=`33821712`, cached_input_tokens=`32924032`, reasoning_output_tokens=`67916`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 946.36 | 2970093 | 44705 | 3014798 | 2759936 | 28662 |
| eval | codex | gpt-5.4 | medium | Success | 189.15 | 146435 | 9034 | 155469 | 104704 | 7395 |
| verify | codex | gpt-5.4 | medium | Fail | 2401.59 | 30561601 | 89844 | 30651445 | 30059392 | 31859 |
| **total** |  |  |  |  | **3537.10** | **33678129** | **143583** | **33821712** | **32924032** | **67916** |


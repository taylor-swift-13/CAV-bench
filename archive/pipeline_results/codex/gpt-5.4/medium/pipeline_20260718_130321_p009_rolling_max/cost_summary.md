# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2012.34`
- Total tokens: input_tokens=`22763131`, output_tokens=`74458`, total_tokens=`22837589`, cached_input_tokens=`22349952`, reasoning_output_tokens=`26052`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 421.41 | 1931475 | 18513 | 1949988 | 1788032 | 6782 |
| eval | codex | gpt-5.4 | medium | Success | 70.33 | 111208 | 2924 | 114132 | 91008 | 1057 |
| verify | codex | gpt-5.4 | medium | Fail | 1520.60 | 20720448 | 53021 | 20773469 | 20470912 | 18213 |
| **total** |  |  |  |  | **2012.34** | **22763131** | **74458** | **22837589** | **22349952** | **26052** |


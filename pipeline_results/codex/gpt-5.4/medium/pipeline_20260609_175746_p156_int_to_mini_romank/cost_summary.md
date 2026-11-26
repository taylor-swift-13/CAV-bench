# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2052.13`
- Total tokens: input_tokens=`18306423`, output_tokens=`50162`, total_tokens=`18356585`, cached_input_tokens=`18044800`, reasoning_output_tokens=`14658`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 201.97 | 632003 | 6693 | 638696 | 558080 | 1142 |
| eval | codex | gpt-5.4 | medium | Success | 118.18 | 138542 | 2990 | 141532 | 118016 | 639 |
| verify | codex | gpt-5.4 | medium | Fail | 1731.98 | 17535878 | 40479 | 17576357 | 17368704 | 12877 |
| **total** |  |  |  |  | **2052.13** | **18306423** | **50162** | **18356585** | **18044800** | **14658** |


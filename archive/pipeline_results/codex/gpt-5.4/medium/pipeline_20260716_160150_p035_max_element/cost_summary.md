# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2062.52`
- Total tokens: input_tokens=`6123920`, output_tokens=`44958`, total_tokens=`6168878`, cached_input_tokens=`5766144`, reasoning_output_tokens=`16152`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 513.60 | 780181 | 13662 | 793843 | 641920 | 4585 |
| eval | codex | gpt-5.4 | medium | Success | 186.04 | 114259 | 2561 | 116820 | 93568 | 691 |
| verify | codex | gpt-5.4 | medium | Fail | 1362.88 | 5229480 | 28735 | 5258215 | 5030656 | 10876 |
| **total** |  |  |  |  | **2062.52** | **6123920** | **44958** | **6168878** | **5766144** | **16152** |


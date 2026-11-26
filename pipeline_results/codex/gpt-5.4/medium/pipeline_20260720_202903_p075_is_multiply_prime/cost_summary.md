# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `341.03`
- Total tokens: input_tokens=`927988`, output_tokens=`16125`, total_tokens=`944113`, cached_input_tokens=`854912`, reasoning_output_tokens=`7074`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 230.08 | 687829 | 11092 | 698921 | 638464 | 5091 |
| eval | codex | gpt-5.4 | medium | Fail | 110.95 | 240159 | 5033 | 245192 | 216448 | 1983 |
| **total** |  |  |  |  | **341.03** | **927988** | **16125** | **944113** | **854912** | **7074** |


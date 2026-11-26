# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `392.40`
- Total tokens: input_tokens=`568358`, output_tokens=`13480`, total_tokens=`581838`, reasoning_output_tokens=`6502`, cached_input_tokens=`474624`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 245.41 | 433617 | 9382 | 442999 | 4152 | 389248 |
| eval | codex | gpt-5.4 | medium | Fail | 146.99 | 134741 | 4098 | 138839 | 2350 | 85376 |
| **total** |  |  |  |  | **392.40** | **568358** | **13480** | **581838** | **6502** | **474624** |


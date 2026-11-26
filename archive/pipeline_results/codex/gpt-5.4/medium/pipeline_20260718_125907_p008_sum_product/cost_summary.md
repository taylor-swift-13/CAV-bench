# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `253.89`
- Total tokens: input_tokens=`546681`, output_tokens=`11320`, total_tokens=`558001`, cached_input_tokens=`486272`, reasoning_output_tokens=`3939`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 178.10 | 434966 | 8071 | 443037 | 395776 | 2974 |
| eval | codex | gpt-5.4 | medium | Fail | 75.79 | 111715 | 3249 | 114964 | 90496 | 965 |
| **total** |  |  |  |  | **253.89** | **546681** | **11320** | **558001** | **486272** | **3939** |


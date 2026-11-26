# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `304.70`
- Total tokens: input_tokens=`785249`, output_tokens=`10546`, total_tokens=`795795`, cached_input_tokens=`712192`, reasoning_output_tokens=`2382`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 187.79 | 652674 | 6541 | 659215 | 596096 | 1513 |
| eval | codex | gpt-5.4 | medium | Fail | 116.91 | 132575 | 4005 | 136580 | 116096 | 869 |
| **total** |  |  |  |  | **304.70** | **785249** | **10546** | **795795** | **712192** | **2382** |


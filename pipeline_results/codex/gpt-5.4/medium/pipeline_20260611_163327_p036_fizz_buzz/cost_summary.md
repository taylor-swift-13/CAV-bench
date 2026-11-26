# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `345.17`
- Total tokens: input_tokens=`481421`, output_tokens=`13381`, total_tokens=`494802`, cached_input_tokens=`422016`, reasoning_output_tokens=`7118`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 217.42 | 354303 | 8925 | 363228 | 313216 | 4865 |
| eval | codex | gpt-5.4 | medium | Fail | 127.75 | 127118 | 4456 | 131574 | 108800 | 2253 |
| **total** |  |  |  |  | **345.17** | **481421** | **13381** | **494802** | **422016** | **7118** |


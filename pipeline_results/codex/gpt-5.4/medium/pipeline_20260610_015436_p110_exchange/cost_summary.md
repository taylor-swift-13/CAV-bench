# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1952.50`
- Total tokens: input_tokens=`18933631`, output_tokens=`57485`, total_tokens=`18991116`, cached_input_tokens=`18592640`, reasoning_output_tokens=`21348`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 208.18 | 505010 | 7655 | 512665 | 458496 | 2253 |
| eval | codex | gpt-5.4 | medium | Success | 110.45 | 254328 | 3543 | 257871 | 171776 | 760 |
| verify | codex | gpt-5.4 | medium | Fail | 1633.87 | 18174293 | 46287 | 18220580 | 17962368 | 18335 |
| **total** |  |  |  |  | **1952.50** | **18933631** | **57485** | **18991116** | **18592640** | **21348** |


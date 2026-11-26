# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `1267.64`
- Total tokens: input_tokens=`13928800`, output_tokens=`55473`, total_tokens=`13984273`, reasoning_output_tokens=`20552`, cached_input_tokens=`13637888`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 235.64 | 670354 | 11226 | 681580 | 4856 | 621696 |
| eval | codex | gpt-5.4 | medium | Success | 63.01 | 108102 | 2746 | 110848 | 905 | 91008 |
| verify | codex | gpt-5.4 | medium | Fail | 968.99 | 13150344 | 41501 | 13191845 | 14791 | 12925184 |
| **total** |  |  |  |  | **1267.64** | **13928800** | **55473** | **13984273** | **20552** | **13637888** |


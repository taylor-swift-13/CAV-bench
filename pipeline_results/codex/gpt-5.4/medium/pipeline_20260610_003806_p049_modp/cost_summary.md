# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `329.60`
- Total tokens: input_tokens=`920737`, output_tokens=`10792`, total_tokens=`931529`, cached_input_tokens=`828672`, reasoning_output_tokens=`2798`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 229.42 | 724792 | 7082 | 731874 | 671360 | 1773 |
| eval | codex | gpt-5.4 | medium | Fail | 100.18 | 195945 | 3710 | 199655 | 157312 | 1025 |
| **total** |  |  |  |  | **329.60** | **920737** | **10792** | **931529** | **828672** | **2798** |


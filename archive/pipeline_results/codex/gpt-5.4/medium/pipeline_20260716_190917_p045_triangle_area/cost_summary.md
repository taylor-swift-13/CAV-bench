# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `380.09`
- Total tokens: input_tokens=`919544`, output_tokens=`14093`, total_tokens=`933637`, cached_input_tokens=`804096`, reasoning_output_tokens=`3800`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 155.51 | 337290 | 5558 | 342848 | 303872 | 1635 |
| eval | codex | gpt-5.4 | medium | Success | 85.39 | 167433 | 3165 | 170598 | 137856 | 957 |
| verify | codex | gpt-5.4 | medium | Fail | 139.19 | 414821 | 5370 | 420191 | 362368 | 1208 |
| **total** |  |  |  |  | **380.09** | **919544** | **14093** | **933637** | **804096** | **3800** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `281.09`
- Total tokens: input_tokens=`814341`, output_tokens=`12886`, total_tokens=`827227`, cached_input_tokens=`720896`, reasoning_output_tokens=`6021`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 176.97 | 652938 | 8007 | 660945 | 578944 | 3837 |
| eval | codex | gpt-5.4 | medium | Fail | 104.12 | 161403 | 4879 | 166282 | 141952 | 2184 |
| **total** |  |  |  |  | **281.09** | **814341** | **12886** | **827227** | **720896** | **6021** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `777.32`
- Total tokens: input_tokens=`4739225`, output_tokens=`20870`, total_tokens=`4760095`, cached_input_tokens=`4531072`, reasoning_output_tokens=`8361`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 641.91 | 4443070 | 16768 | 4459838 | 4295168 | 7274 |
| eval | codex | gpt-5.4 | medium | Fail | 135.41 | 296155 | 4102 | 300257 | 235904 | 1087 |
| **total** |  |  |  |  | **777.32** | **4739225** | **20870** | **4760095** | **4531072** | **8361** |


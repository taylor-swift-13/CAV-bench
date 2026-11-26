# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2270.63`
- Total tokens: input_tokens=`29065556`, output_tokens=`54022`, total_tokens=`29119578`, cached_input_tokens=`28599424`, reasoning_output_tokens=`17653`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 203.50 | 551992 | 6828 | 558820 | 510720 | 2318 |
| eval | codex | gpt-5.4 | medium | Success | 73.85 | 99057 | 2553 | 101610 | 83840 | 829 |
| verify | codex | gpt-5.4 | medium | Success | 1993.28 | 28414507 | 44641 | 28459148 | 28004864 | 14506 |
| **total** |  |  |  |  | **2270.63** | **29065556** | **54022** | **29119578** | **28599424** | **17653** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `321.07`
- Total tokens: input_tokens=`688901`, output_tokens=`11991`, total_tokens=`700892`, cached_input_tokens=`587136`, reasoning_output_tokens=`4157`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 227.16 | 538718 | 8756 | 547474 | 468224 | 3651 |
| eval | codex | gpt-5.4 | medium | Fail | 93.91 | 150183 | 3235 | 153418 | 118912 | 506 |
| **total** |  |  |  |  | **321.07** | **688901** | **11991** | **700892** | **587136** | **4157** |


# Pipeline Cost Summary

- Stages accounted: `2`
- Total wall-clock (sum of serial stages, seconds): `256.14`
- Total tokens: input_tokens=`619047`, output_tokens=`11438`, total_tokens=`630485`, reasoning_output_tokens=`4412`, cached_input_tokens=`550912`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | reasoning_output_tokens | cached_input_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 183.16 | 507262 | 8464 | 515726 | 3643 | 460416 |
| eval | codex | gpt-5.4 | medium | Fail | 72.98 | 111785 | 2974 | 114759 | 769 | 90496 |
| **total** |  |  |  |  | **256.14** | **619047** | **11438** | **630485** | **4412** | **550912** |


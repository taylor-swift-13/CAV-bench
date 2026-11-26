# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `2222.49`
- Total tokens: input_tokens=`31200927`, output_tokens=`67756`, total_tokens=`31268683`, cached_input_tokens=`30837120`, reasoning_output_tokens=`25248`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 245.44 | 683774 | 10345 | 694119 | 609792 | 4740 |
| eval | codex | gpt-5.4 | medium | Success | 76.50 | 123792 | 2707 | 126499 | 106752 | 699 |
| verify | codex | gpt-5.4 | medium | Fail | 1900.55 | 30393361 | 54704 | 30448065 | 30120576 | 19809 |
| **total** |  |  |  |  | **2222.49** | **31200927** | **67756** | **31268683** | **30837120** | **25248** |


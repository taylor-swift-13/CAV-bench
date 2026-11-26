# Pipeline Cost Summary

- Stages accounted: `3`
- Total wall-clock (sum of serial stages, seconds): `872.77`
- Total tokens: input_tokens=`2523371`, output_tokens=`26974`, total_tokens=`2550345`, cached_input_tokens=`2353792`, reasoning_output_tokens=`10877`

| Stage | Agent | Model | Reasoning effort | Status | Wall (s) | input_tokens | output_tokens | total_tokens | cached_input_tokens | reasoning_output_tokens |
|---|---|---|---|---|---|---|---|---|---|---|
| contract | codex | gpt-5.4 | medium | Success | 394.65 | 1006189 | 12277 | 1018466 | 937216 | 6212 |
| eval | codex | gpt-5.4 | medium | Success | 208.95 | 362079 | 7357 | 369436 | 322816 | 3057 |
| verify | codex | gpt-5.4 | medium | Success | 269.17 | 1155103 | 7340 | 1162443 | 1093760 | 1608 |
| **total** |  |  |  |  | **872.77** | **2523371** | **26974** | **2550345** | **2353792** | **10877** |


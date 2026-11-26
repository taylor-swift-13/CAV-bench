# DeepSeek V4 Pro local token recovery

Generated: 2026-07-14

## Result

| Case | Input tokens | Cached input | Uncached input | Output tokens | Reasoning output | Total tokens | Source |
|---|---:|---:|---:|---:|---:|---:|---|
| p003_below_zero | 17,994,179 | 17,734,656 | 259,523 | 109,716 | 42,066 | 18,103,895 | Exact `turn.completed.usage` |
| p006_parse_nested_parens | 9,830,331 | 9,640,983 | 189,348 | 76,651 | 34,840 | 9,906,982 | Locally reconstructed |
| p008_sum_product | 16,196,978 | 15,935,421 | 261,557 | 103,882 | 50,857 | 16,300,860 | Locally reconstructed |
| p076_is_simple_power | 3,879,730 | 3,780,588 | 99,142 | 22,544 | 16,279 | 3,902,274 | Locally reconstructed |
| p082_prime_length | 13,498,544 | 13,267,209 | 231,335 | 67,651 | 52,345 | 13,566,195 | Locally reconstructed |
| p121_solutions | 19,676,154 | 19,109,675 | 566,479 | 142,761 | 72,703 | 19,818,915 | Locally reconstructed |
| **Total** | **81,075,916** | **79,468,532** | **1,607,384** | **523,205** | **269,090** | **81,599,121** | One exact, five reconstructed |

`reasoning_output_tokens` is a subset of `output_tokens`, matching the Codex CLI usage convention. It is not added again to `total_tokens`.

## Method

The five failed Codex runs contain `turn.failed` rather than `turn.completed`, so their stdout JSONL has no terminal usage object. The complete event streams still preserve every completed reasoning item, command, tool result, and agent message.

Recovery used the following local evidence:

1. Replay the ordered `item.completed` stream and rebuild the cumulative context before each command/tool round.
2. Tokenize prompt, reasoning, command, message, and tool-output text consistently with `o200k_base` to obtain stable event features.
3. Calibrate input, cached-input, output, and reasoning-output features against two completed local runs of the same Codex wrapper and `deepseek-v4-pro` model:
   - `p003_below_zero`: input 17,994,179; output 109,716.
   - archived `p015_string_sequence`: input 6,710,071; output 86,828.
4. Apply the fitted coefficients to the five interrupted runs. The two calibration points disagree by roughly 3-5% under single-point extrapolation, so reconstructed values are reported with medium confidence and an expected error of approximately 5-10%. `p121_solutions` is the least certain because its tool output is substantially larger than either calibration run.

## Integrity note

These values are locally reconstructed usage, not byte-count approximations and not values downloaded from the Volcengine billing ledger. They are deliberately stored under `Locally reconstructed ...` fields in each `metrics.md`; the existing `Agent CLI ...` fields are reserved for provider-reported terminal usage.

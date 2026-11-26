# QCP 2.1.0 GT 修复与重放报告

全部 140 题通过：重新执行 symexec、编译任务辅助库和策略、编译新生成的 goal/auto、手工证明及 goal_check。

| GT 来源 | 总数 | 通过 |
|---|---:|---:|
| main | 102 | 102 |
| 2.0.3 | 30 | 30 |
| 2.0.4 | 8 | 8 |

## 修改边界

- 所有修改均在隔离审计副本的 GT 内；没有合并或 push。
- 140 题的可执行 C token 序列和所有 Require/Ensure contract 注释块保持不变。
- 原三个分支的 1,146 个已记录源文件哈希保持不变；原数学 spec/辅助定义文件保持不变。
- 手工证明及新增私有辅助库未增加 Admitted/admit/Abort/Axiom/Parameter 标记。原有符号字面量参数和底层库的信任边界保持不变。

## 兼容修复方式

1. 通过 GT 私有兼容引理和 tactic 适配新版纯前提提取方式，保留原证明主体。
2. 按完整前提集合对齐新版分支编号，修复返回分支和 SL 析取的选择。
3. 对齐指针尺寸别名、匿名结构体字段名称、字符宽度和已关闭的数组尾段步骤。
4. 为新版产生的状态重命名义务显式提供已有状态作为存在量词见证；复用原数学引理。
5. p088 仅调整调用 annotation 的绑定；p114 将旧 LongArray 策略包装为 GT 私有的 Int64Array 实例，策略证明复用官方模板并重新检查。

## 验证口径

QCP 官方 tag `QCP-v2.1.0`，commit `8ed089eb91746e14ab04ad99eb97e29effa4ecc6`；Coq 8.20.1。
每题的生成文件均由 QCP 重新生成，没有手工修改 goal/auto/goal_check。自动证明部分沿用 QCP 原有的生成与验收机制；本次工作没有为其 SMT 结果额外构造独立证明证书。

## 位置

- GT 副本：`/home/yangfp/CAV/gt-qcp210-audit-20261126/batches/<branch>/ground_truth/`
- 不可变修复前快照：`/home/yangfp/CAV/gt-qcp210-audit-20261126/repair-baseline/`
- 最终逐题结果与日志：`/home/yangfp/CAV/gt-qcp210-audit-20261126/final-replay/`

## 逐题结果

| 任务 | 来源 | 完整重放 | 修改文件数（不含生成文件） |
|---|---|---|---:|
| p001_separate_paren_groups | 2.0.3 | PASS | 3 |
| p003_below_zero | main | PASS | 2 |
| p005_intersperse | main | PASS | 2 |
| p006_parse_nested_parens | main | PASS | 1 |
| p007_filter_by_substring | 2.0.3 | PASS | 2 |
| p008_sum_product | main | PASS | 0 |
| p009_rolling_max | main | PASS | 2 |
| p010_make_palindrome | main | PASS | 2 |
| p011_string_xor | main | PASS | 2 |
| p012_longest | 2.0.3 | PASS | 3 |
| p013_greatest_common_divisor | 2.0.3 | PASS | 0 |
| p014_all_prefixes | 2.0.3 | PASS | 0 |
| p015_string_sequence | main | PASS | 2 |
| p016_count_distinct_characters | main | PASS | 2 |
| p017_parse_music | main | PASS | 2 |
| p018_how_many_times | main | PASS | 2 |
| p023_strlen | main | PASS | 1 |
| p024_largest_divisor | 2.0.3 | PASS | 2 |
| p025_factorize | main | PASS | 2 |
| p026_remove_duplicates | main | PASS | 2 |
| p027_filp_case | main | PASS | 2 |
| p028_concatenate | 2.0.3 | PASS | 3 |
| p029_filter_by_prefix | 2.0.3 | PASS | 2 |
| p031_is_prime | 2.0.3 | PASS | 2 |
| p033_sort_third | main | PASS | 2 |
| p034_unique | main | PASS | 2 |
| p036_fizz_buzz | 2.0.3 | PASS | 0 |
| p038_decode_cyclic | main | PASS | 2 |
| p039_prime_fib | 2.0.3 | PASS | 3 |
| p040_triples_sum_to_zero | main | PASS | 2 |
| p041_car_race_collision | 2.0.3 | PASS | 2 |
| p042_incr_list | main | PASS | 2 |
| p043_pairs_sum_to_zero | main | PASS | 2 |
| p044_change_base | main | PASS | 2 |
| p046_fib4 | main | PASS | 2 |
| p048_is_palindrome | main | PASS | 1 |
| p049_modp | 2.0.3 | PASS | 0 |
| p050_decode_shift | main | PASS | 2 |
| p051_remove_vowels | main | PASS | 2 |
| p052_below_threshold | main | PASS | 2 |
| p053_add | 2.0.4 | PASS | 0 |
| p054_same_chars | main | PASS | 0 |
| p055_fib | main | PASS | 0 |
| p056_correct_bracketing | main | PASS | 2 |
| p058_common | main | PASS | 2 |
| p059_largest_prime_factor | 2.0.4 | PASS | 0 |
| p060_sum_to_n | 2.0.4 | PASS | 0 |
| p061_correct_bracketing | main | PASS | 2 |
| p063_fibfib | main | PASS | 0 |
| p064_vowels_count | main | PASS | 1 |
| p065_circular_shift | main | PASS | 2 |
| p066_digitSum | main | PASS | 2 |
| p067_fruit_distribution | main | PASS | 1 |
| p068_pluck | main | PASS | 2 |
| p069_search | main | PASS | 2 |
| p070_strange_sort_list | main | PASS | 2 |
| p072_will_it_fly | main | PASS | 2 |
| p073_smallest_change | main | PASS | 2 |
| p074_total_match | 2.0.3 | PASS | 3 |
| p075_is_multiply_prime | 2.0.4 | PASS | 0 |
| p076_is_simple_power | main | PASS | 2 |
| p077_iscuber | 2.0.4 | PASS | 1 |
| p078_hex_key | main | PASS | 2 |
| p079_decimal_to_binary | main | PASS | 2 |
| p080_is_happy | main | PASS | 1 |
| p082_prime_length | main | PASS | 1 |
| p083_starts_one_ends | 2.0.4 | PASS | 0 |
| p084_solve | main | PASS | 2 |
| p085_add | main | PASS | 0 |
| p086_anti_shuffle | main | PASS | 2 |
| p087_get_row | 2.0.3 | PASS | 3 |
| p088_sort_array | main | PASS | 3 |
| p089_encrypt | main | PASS | 2 |
| p090_next_smallest | main | PASS | 2 |
| p091_is_bored | main | PASS | 1 |
| p093_encode | main | PASS | 2 |
| p094_skjkasdkd | main | PASS | 2 |
| p095_check_dict_case | 2.0.3 | PASS | 3 |
| p096_count_up_to | main | PASS | 2 |
| p097_multiply | 2.0.4 | PASS | 0 |
| p098_count_upper | main | PASS | 1 |
| p100_make_a_pile | main | PASS | 0 |
| p101_words_string | 2.0.3 | PASS | 3 |
| p102_choose_num | main | PASS | 2 |
| p103_rounded_avg | main | PASS | 2 |
| p104_unique_digits | main | PASS | 2 |
| p105_by_length | 2.0.3 | PASS | 3 |
| p106_f | main | PASS | 0 |
| p107_even_odd_palindrome | main | PASS | 2 |
| p108_count_nums | main | PASS | 2 |
| p109_move_one_ball | main | PASS | 2 |
| p110_exchange | main | PASS | 0 |
| p111_histogram | 2.0.4 | PASS | 3 |
| p112_reverse_delete | 2.0.3 | PASS | 3 |
| p113_odd_count | 2.0.3 | PASS | 2 |
| p114_minSubArraySum | main | PASS | 8 |
| p115_max_fill | 2.0.3 | PASS | 3 |
| p116_sort_array | main | PASS | 2 |
| p117_select_words | 2.0.3 | PASS | 3 |
| p118_get_closest_vowel | main | PASS | 2 |
| p119_match_parens | main | PASS | 2 |
| p120_maximum | main | PASS | 2 |
| p121_solutions | main | PASS | 0 |
| p122_add_elements | main | PASS | 0 |
| p123_get_odd_collatz | main | PASS | 2 |
| p124_valid_date | main | PASS | 2 |
| p125_split_words | 2.0.3 | PASS | 3 |
| p126_is_sorted | main | PASS | 2 |
| p127_intersection | main | PASS | 1 |
| p128_prod_signs | main | PASS | 2 |
| p129_minPath | 2.0.3 | PASS | 3 |
| p130_tri | main | PASS | 2 |
| p131_digits | main | PASS | 2 |
| p132_is_nested | main | PASS | 1 |
| p134_check_if_last_char_is_a_letter | main | PASS | 1 |
| p135_can_arrange | main | PASS | 2 |
| p136_largest_smallest_integers | main | PASS | 2 |
| p138_is_equal_to_sum_even | main | PASS | 0 |
| p139_special_factorial | main | PASS | 2 |
| p140_fix_spaces | main | PASS | 2 |
| p141_file_name_check | main | PASS | 2 |
| p142_sum_squares | main | PASS | 2 |
| p143_words_in_sentence | main | PASS | 2 |
| p144_simplify | main | PASS | 2 |
| p145_order_by_points | main | PASS | 2 |
| p146_specialFilter | main | PASS | 2 |
| p147_get_matrix_triples | 2.0.3 | PASS | 2 |
| p148_bf | 2.0.3 | PASS | 3 |
| p149_sorted_list_sum | 2.0.3 | PASS | 3 |
| p150_x_or_y | main | PASS | 2 |
| p152_compare | main | PASS | 2 |
| p153_Strongest_Extension | 2.0.3 | PASS | 3 |
| p154_cycpattern_check | main | PASS | 2 |
| p155_even_odd_count | main | PASS | 2 |
| p156_int_to_mini_romank | main | PASS | 2 |
| p158_find_max | 2.0.3 | PASS | 3 |
| p159_eat | main | PASS | 0 |
| p160_do_algebra | 2.0.3 | PASS | 3 |
| p161_solve | main | PASS | 2 |
| p163_generate_integers | main | PASS | 2 |

## 本地复现

在当前 WSL 环境中重新执行全部完整重放：

```sh
python3 /mnt/c/Users/50635/Documents/Codex/2026-10-24/zhe/work/qcp210_final_replay.py batch --force
```

源码压缩包保留三个来源分支的目录区分；没有将它们合并为一个仓库。`gt-only-repair.patch` 仅供审阅，本次未将其应用到原分支。

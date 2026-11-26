# MBPP Import Report

## Selection

- Task id range: 511-600 (90 ids)
- Source typed tasks: 400
- Source MBPP tasks: 974
- Source: Google Research full MBPP source from `https://raw.githubusercontent.com/google-research/google-research/master/mbpp/mbpp.jsonl`
- Selected typed tasks present locally before exclusion: 41
- Selected MBPP source tasks present before exclusion: 90

## Results

- Imported: 80
- Excluded: 10
- Skipped: 0

## Missing Source Tasks

- Missing from local typed source: 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 561, 570, 571, 575, 590, 596
- Missing from MBPP source: none

## Excluded Problems

- `mbpp_512`: multi-function source: flatten + count_element_freq; nested tuple helper is a separate exposed top-level function
- `mbpp_520`: multi-function source: find_lcm + get_lcm; gcd/lcm helper logic is exposed as a separate top-level function
- `mbpp_541`: multi-function source: get_sum + check_abundant
- `mbpp_545`: multi-function source: take_L_and_F_set_bits + toggle_F_and_L_bits
- `mbpp_550`: overlaps HumanEval p035_max_element: maximum element of an integer array
- `mbpp_557`: overlaps HumanEval p027_filp_case: toggle character case in a string
- `mbpp_567`: overlaps HumanEval p126_is_sorted: sorted-list predicate
- `mbpp_580`: multi-function source: even_ele + extract_even; nested tuple traversal helper is a separate exposed top-level function
- `mbpp_592`: multi-function source: binomial_Coeff + sum_Of_product
- `mbpp_599`: overlaps HumanEval p060_sum_to_n: sum of first n natural numbers is a primary returned component

## Skipped Reason Counts


## Skipped Problems


# Issues

## Resolved

- QCP parser rejected angle-bracket standard includes. Removed unused standard includes from the active QCP mirror and kept the verification headers.
- QCP parser did not model `<stdbool.h>`. Added the QCP-style `typedef int bool;` shim and replaced `true`/`false` returns with equivalent `1`/`0` literals.
- Initial loop invariant did not carry a strong enough bound for the outer `for` increment after the inner loop. Split the bounds: outer invariant uses `i <= 31623`, inner invariant uses `i <= 31622`.
- Manual VC `p075_is_multiply_prime_entail_wit_3` required quotient facts after `a = a / i`. Proved it in `p075_is_multiply_prime_proof_manual.v` using `Z.quot_le_lower_bound` and `Z.quot_lt_upper_bound`.

## References Read

- `../skills/verify/SKILL.md`
- QCP official skills and requested docs under `.agents/skills/`
- Related allowed example: `QCP_examples/QCP_demos_LLM/simple_arith/test_prime.c`
- Related allowed proof example: `SeparationLogic/examples/QCP_demos_LLM/simple_arith/test_prime_proof_manual.v`

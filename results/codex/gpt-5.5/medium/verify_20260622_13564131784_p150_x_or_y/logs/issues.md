# Issues

- Initial annotation lacked a loop invariant for the divisor search. Added a predicate-first invariant linking `isp` to processed divisors.
- VC checking found the `isp == 0` branch needed a proper divisor witness. Strengthened the invariant from `d < i` to `d < n && d < i`.
- Manual VCs required arithmetic reasoning about `Z.rem`, `Z.quot`, and `Znumtheory.prime`. Proved all obligations in `p150_x_or_y_proof_manual.v` without `Admitted` or extra `Axiom`.

Reference material used: repo verify skill, QCP annotation/checking/proving/final-check skills and docs, and QCP_demos_LLM style examples searched for loop invariant/proof patterns.

Final Result: Success

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Parameter count_digit7 : Z -> Z.
Parameter fizzbuzz_upto : Z -> Z.

Definition div_by_11_or_13 (i : Z) : bool :=
  Z.eqb (i mod 11) 0 || Z.eqb (i mod 13) 0.

Definition problem_36_spec_z (n output : Z) : Prop :=
  output = fizzbuzz_upto n.

Axiom count_digit7_step :
  forall q,
    0 < q ->
    count_digit7 q =
      (if Z.eqb (q mod 10) 7 then 1 else 0) + count_digit7 (q / 10).

Axiom count_digit7_zero : count_digit7 0 = 0.

Axiom count_digit7_nonneg :
  forall q, 0 <= q -> 0 <= count_digit7 q.

Axiom fizzbuzz_upto_zero : fizzbuzz_upto 0 = 0.

Axiom fizzbuzz_upto_step :
  forall i,
    0 <= i ->
    fizzbuzz_upto (i + 1) =
      fizzbuzz_upto i + if div_by_11_or_13 i then count_digit7 i else 0.

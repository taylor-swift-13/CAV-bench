Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Open Scope Z_scope.

Lemma prime_divisor_exists (n : Z) : 1 < n -> exists p, prime p /\ (p | n).
Proof.
  apply (well_founded_induction (Z.lt_wf 2)
    (fun n => 1 < n -> exists p, prime p /\ (p | n))).
  intros x IH Hx.
  destruct (prime_dec x) as [Hp | Hnp].
  exists x. split; [exact Hp | apply Z.divide_refl].
  assert (Hex : exists d, 1 < d < x /\ (d | x)) by (apply not_prime_divide; auto).
  destruct Hex as [d [[Hd1 Hd2] Hdivd]].
  assert (Hrec : 2 <= d < x) by lia.
  pose proof (IH d Hrec Hd1) as Hpdiv.
  destruct Hpdiv as [p [Hpp Hdivp]].
  exists p. split; auto. apply Z.divide_trans with d; auto.
Qed.

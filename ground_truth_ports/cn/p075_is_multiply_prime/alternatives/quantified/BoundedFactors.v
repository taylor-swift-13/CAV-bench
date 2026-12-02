From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Definition prime (p : Z) :=
  2 <= p /\ forall d, 2 <= d < p -> Z.rem p d <> 0.
Definition prime_cn (p : Z) :=
  2 <= p /\ forall d, 2 <= d <= 24 -> d >= p \/ Z.rem p d <> 0.

Lemma prime_agrees p : p <= 24 -> (prime p <-> prime_cn p).
Proof.
  intros B. unfold prime, prime_cn. split; intros [P H]; split; auto.
  - intros d D. destruct (Z_lt_ge_dec d p); [right; apply H; lia|auto].
  - intros d D. destruct (H d ltac:(lia)); lia.
Qed.

Definition three a := exists p q r,
    prime p /\ prime q /\ prime r /\ a=p*q*r.
Definition bounded_three a := exists p q r,
    2<=p<=4 /\ 2<=q<=7 /\ 2<=r<=24 /\ p<=q<=r /\
    prime_cn p /\ prime_cn q /\ prime_cn r /\ a=p*q*r.

Lemma sorted_bounded a p q r :
  a<100 -> p<=q<=r -> prime p -> prime q -> prime r -> a=p*q*r ->
  bounded_three a.
Proof.
  intros A S P Q R E. assert (B:2<=p /\ 2<=q /\ 2<=r) by
      (unfold prime in *; tauto). destruct B as [Bp [Bq Br]].
  assert (mono: forall x y z u v w:Z, 0<=x<=u -> 0<=y<=v -> 0<=z<=w ->
           x*y*z <= u*v*w).
  { intros. apply Z.mul_le_mono_nonneg; try nia. }
  assert (B4:p<=4) by (destruct (Z_le_gt_dec p 4); auto;
      pose proof (mono 5 5 5 p q r ltac:(lia) ltac:(lia) ltac:(lia)); lia).
  assert (B7:q<=7) by (destruct (Z_le_gt_dec q 7); auto;
      pose proof (mono 2 8 8 p q r ltac:(lia) ltac:(lia) ltac:(lia)); lia).
  assert (B24:r<=24) by (destruct (Z_le_gt_dec r 24); auto;
      pose proof (mono 2 2 25 p q r ltac:(lia) ltac:(lia) ltac:(lia)); lia).
  exists p,q,r. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  repeat first [apply conj | solve [apply prime_agrees; lia || assumption] | assumption].
Qed.

Theorem bounded_quantifiers_exact a : 2<=a<100 -> (three a <-> bounded_three a).
Proof.
  intros A. split.
  - intros [p [q [r [P [Q [R E]]]]]].
    destruct (Z_le_gt_dec p q), (Z_le_gt_dec p r), (Z_le_gt_dec q r);
      first [lia | eapply (sorted_bounded a p q r); first [assumption|lia|nia]
                 | eapply (sorted_bounded a p r q); first [assumption|lia|nia]
                 | eapply (sorted_bounded a q p r); first [assumption|lia|nia]
                 | eapply (sorted_bounded a q r p); first [assumption|lia|nia]
                 | eapply (sorted_bounded a r p q); first [assumption|lia|nia]
                 | eapply (sorted_bounded a r q p); first [assumption|lia|nia]].
  - intros [p [q [r [B [C [D [S [P [Q [R E]]]]]]]]]].
    exists p,q,r. split; [apply prime_agrees; lia || assumption|].
    split; [apply prime_agrees; lia || assumption|].
    split; [apply prime_agrees; lia || assumption|assumption].
Qed.

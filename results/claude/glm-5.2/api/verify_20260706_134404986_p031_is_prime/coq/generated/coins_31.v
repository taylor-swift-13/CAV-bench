Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.

Open Scope Z_scope.

Definition IsPrime_z (n : Z) : Prop :=
  1 < n /\ (forall d : Z, 1 < d -> d < n -> Z.rem n d <> 0).

Definition problem_31_spec_z (n : Z) (output : Z) : Prop :=
  IsPrime_z n <-> output = 1.

Lemma rem_zero_div_exact : forall a b, b <> 0 -> Z.rem a b = 0 -> a = b * (a / b).
Proof.
  intros a b Hneq Hrem.
  assert (Hd : Z.divide b a) by (apply (proj1 (Z.rem_divide a b Hneq)); exact Hrem).
  destruct Hd as [c Hc].
  assert (Hcdiv : c = a / b).
  { rewrite Hc. symmetry. apply Z.div_mul. exact Hneq. }
  rewrite <- Hcdiv. rewrite Hc. ring.
Qed.

Lemma has_small_factor : forall n j,
  2 <= n -> 2 <= j -> j < n -> Z.rem n j = 0 ->
  exists d, 2 <= d /\ d * d <= n /\ Z.rem n d = 0.
Proof.
  intros n j Hn Hj Hlt Hrem.
  assert (Hjd : n = j * (n / j)) by (apply rem_zero_div_exact; [lia | assumption]).
  set (e := n / j) in *.
  assert (He : 2 <= e) by nia.
  destruct (Z.le_gt_cases j e) as [Hje | Hje].
  - exists j. split; [assumption |]. split; [nia | assumption].
  - exists e. split; [assumption |]. split.
    + rewrite Hjd. nia.
    + rewrite Hjd. apply Z.rem_mul. lia.
Qed.

Lemma no_small_divisor_implies_prime : forall n i,
  2 <= n -> 2 <= i -> i * i > n ->
  (forall k, 2 <= k /\ k < i -> Z.rem n k <> 0) ->
  forall j, 0 < j /\ j < n -> Z.rem n j = 0 -> j <= 1.
Proof.
  intros n i Hn Hi Hsq Hnodiv j [Hjpos Hjlt] Hjdiv.
  destruct (Z.le_gt_cases j 1) as [Hjle1 | Hjgt1].
  - assumption.
  - assert (Hj2 : 2 <= j) by lia.
    exfalso.
    destruct (has_small_factor n j Hn Hj2 Hjlt Hjdiv) as [d [Hd2 [Hdsq Hddiv]]].
    assert (Hdlti : d < i) by nia.
    apply (Hnodiv d); [nia | assumption].
Qed.

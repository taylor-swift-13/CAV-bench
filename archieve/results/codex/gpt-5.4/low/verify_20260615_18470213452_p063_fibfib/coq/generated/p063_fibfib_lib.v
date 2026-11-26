Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import p063_fibfib.

Local Open Scope Z_scope.

Lemma fibfib_fuel_closed :
  forall m fuel,
    (m <= fuel)%nat ->
    fibfib_fuel fuel (Z.of_nat m) = Z.of_nat (fibfib_nat m).
Proof.
  fix IH 1.
  intros m fuel Hle.
  destruct m as [| [| [|m']]].
  - simpl. destruct fuel; reflexivity.
  - simpl. destruct fuel; [lia|reflexivity].
  - simpl. destruct fuel; [lia|reflexivity].
  - destruct fuel as [|fuel']; [lia|].
    simpl.
    repeat rewrite Z.eqb_neq by lia.
    replace (Z.of_nat (S (S (S m'))) - 1) with (Z.of_nat (S (S m'))) by lia.
    replace (Z.of_nat (S (S (S m'))) - 2) with (Z.of_nat (S m')) by lia.
    replace (Z.of_nat (S (S (S m'))) - 3) with (Z.of_nat m') by lia.
    rewrite (IH (S (S m')) fuel') by lia.
    rewrite (IH (S m') fuel') by lia.
    rewrite (IH m' fuel') by lia.
    simpl.
    rewrite Nat2Z.inj_add.
    rewrite Nat2Z.inj_add.
    lia.
Qed.

Lemma fibfib_closed :
  forall m,
    fibfib (Z.of_nat m) = Z.of_nat (fibfib_nat m).
Proof.
  intro m.
  unfold fibfib.
  apply fibfib_fuel_closed.
  lia.
Qed.

Lemma fibfib_recurrence :
  forall i,
    3 <= i ->
    fibfib i = fibfib (i - 1) + fibfib (i - 2) + fibfib (i - 3).
Proof.
  intros i Hi.
  rewrite (Z2Nat.id i) at 1 by lia.
  rewrite fibfib_closed.
  assert (Hi1 : 0 <= i - 1) by lia.
  assert (Hi2 : 0 <= i - 2) by lia.
  assert (Hi3 : 0 <= i - 3) by lia.
  replace (i - 1) with (Z.of_nat (Z.to_nat (i - 1))) by (rewrite Z2Nat.id by lia; reflexivity).
  replace (i - 2) with (Z.of_nat (Z.to_nat (i - 2))) by (rewrite Z2Nat.id by lia; reflexivity).
  replace (i - 3) with (Z.of_nat (Z.to_nat (i - 3))) by (rewrite Z2Nat.id by lia; reflexivity).
  rewrite !fibfib_closed.
  replace (Z.to_nat i) with (S (S (S (Z.to_nat (i - 3))))) by
    (replace i with ((i - 3) + 3) by lia;
     rewrite Z2Nat.inj_add by lia;
     change (Pos.to_nat 3) with 3%nat; lia).
  replace (Z.to_nat (i - 1)) with (S (S (Z.to_nat (i - 3)))) by
    (replace (i - 1) with ((i - 3) + 2) by lia;
     rewrite Z2Nat.inj_add by lia;
     change (Pos.to_nat 2) with 2%nat; lia).
  replace (Z.to_nat (i - 2)) with (S (Z.to_nat (i - 3))) by
    (replace (i - 2) with ((i - 3) + 1) by lia;
     rewrite Z2Nat.inj_add by lia;
     change (Pos.to_nat 1) with 1%nat; lia).
  simpl fibfib_nat.
  rewrite Nat2Z.inj_add.
  rewrite Nat2Z.inj_add.
  lia.
Qed.

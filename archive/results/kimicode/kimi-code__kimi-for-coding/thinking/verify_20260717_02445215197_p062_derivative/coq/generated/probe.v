Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p062_derivative.
Import ListNotations.
Open Scope Z_scope.

Lemma derivative_from_62_app (k : Z) (l : list Z) (x : Z) :
  derivative_from_62 k (l ++ [x]) = derivative_from_62 k l ++ [(k + Zlength l) * x].
Proof.
  revert k.
  induction l; intros k.
  - simpl. rewrite Zlength_nil. rewrite Z.add_0_r. reflexivity.
  - simpl. rewrite IHl. rewrite Zlength_cons.
    replace ((k + Z.succ (Zlength l)) * x) with ((k + 1 + Zlength l) * x).
    + reflexivity.
    + rewrite <- Z.add_1_r. ring.
Qed.

Lemma Zlength_firstn_le (A : Type) (n : nat) (l : list A) :
  (n <= length l)%nat -> Zlength (firstn n l) = Z.of_nat n.
Proof.
  intros H.
  rewrite Zlength_correct.
  rewrite length_firstn.
  rewrite Nat.min_l by auto.
  reflexivity.
Qed.

Lemma Zlength_tl (l : list Z) :
  l <> [] -> Zlength (tl l) = Zlength l - 1.
Proof.
  destruct l; simpl; intros H.
  - contradiction H. reflexivity.
  - rewrite Zlength_cons. lia.
Qed.

Lemma Znth_tl_lt (l : list Z) (i : Z) :
  1 <= i -> i < Zlength l -> Znth i l 0 = Znth (i - 1) (tl l) 0.
Proof.
  unfold Znth.
  destruct l as [| a l']; simpl; intros Hi1 Hi2.
  - destruct (Z.to_nat i); destruct (Z.to_nat (i - 1)); reflexivity.
  - destruct (Z.to_nat i) eqn:Hi0.
    + exfalso. lia.
    + replace (Z.to_nat (i - 1)) with n by lia.
      reflexivity.
Qed.

Lemma firstn_S_app2 (A : Type) (n : nat) (l : list A) (d : A) :
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  revert l.
  induction n; intros l Hlen.
  - destruct l; simpl in *; try lia. reflexivity.
  - destruct l; simpl in *; try lia.
    rewrite IHn by lia. reflexivity.
Qed.

Check firstn_S_app2.

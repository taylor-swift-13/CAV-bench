Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import compcert.lib.Zbits.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p088_sort_array.
Local Open Scope sac.

(** Small Z helpers *)

Lemma Z_succ_le_lt : forall (n m : Z),
  Z.succ n <= m -> n < m.
Proof.
  intros. lia.
Qed.

Lemma Z_sub_succ_lt : forall (a b : Z),
  0 <= b -> a - Z.succ b < a.
Proof.
  intros.
  apply Z.le_lt_trans with (m := a - 1).
  - assert (Z.succ b >= 1) by lia. lia.
  - lia.
Qed.

Lemma Z_geb_false_iff_lt : forall (n m : Z),
  Z.geb n m = false <-> n < m.
Proof.
  intros. rewrite Z.geb_leb. split; lia.
Qed.

Lemma Z_div2_le_self : forall (m : Z),
  0 <= m -> m / 2 <= m.
Proof.
  intros.
  destruct (Z.eq_dec m 0) as [Hm | Hm].
  - subst. reflexivity.
  - assert (m > 0) by lia.
    apply Z.lt_le_incl.
    apply Z_div_lt; lia.
Qed.

Lemma Z_lt_div2_le_pred : forall (n size : Z),
  0 <= size -> n < size / 2 -> n <= size - 1.
Proof.
  intros.
  assert (n < size) by (apply Z.lt_le_trans with (m := size / 2); auto; apply Z_div2_le_self; lia).
  lia.
Qed.

Lemma Z_succ_le_div2_mirror_pos : forall (n size : Z),
  0 <= size -> Z.succ n <= size / 2 -> 0 <= size - 1 - n.
Proof.
  intros.
  assert (Z.succ n <= size) by (apply Z.le_trans with (m := size / 2); auto; apply Z_div2_le_self; lia).
  lia.
Qed.

Lemma reverse_loop_index_diff : forall (size n : Z),
  0 <= size -> Z.succ n <= size / 2 -> n <> size - 1 - n.
Proof.
  intros size n H Hle Heq.
  assert (size = 2 * n + 1) by lia.
  subst size.
  replace (2 * n + 1) with (1 + n * 2) in Hle by lia.
  rewrite Z.div_add in Hle by lia.
  replace (1 / 2) with 0 in Hle by (symmetry; apply Zdiv_small; lia).
  lia.
Qed.

Lemma range_ri : forall (size n' : Z),
  0 <= size -> 0 <= n' -> n' < size -> 0 <= size - 1 - n' < size.
Proof.
  intros. split; [ lia | replace (size - 1 - n') with (size - Z.succ n') by ring; apply Z_sub_succ_lt; lia ].
Qed.

(** Properties of copy_prefix *)

Lemma copy_prefix_app : forall (i : Z) (input : list Z),
  0 <= i ->
  copy_prefix (i + 1) input = copy_prefix i input ++ (Znth i input 0 :: nil).
Proof.
  intros.
  unfold copy_prefix.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  reflexivity.
Qed.

Lemma copy_prefix_Zlength : forall (n : Z) (l : list Z),
  0 <= n -> Zlength (copy_prefix n l) = n.
Proof.
  intros.
  unfold copy_prefix.
  rewrite Zlength_correct.
  remember (Z.to_nat n) as m.
  replace n with (Z.of_nat m) by (subst; rewrite Z2Nat.id; auto; lia).
  clear Heqm n H.
  assert (length (copy_prefix_nat m l) = m).
  { induction m; simpl; auto; rewrite length_app, IHm; simpl; lia. }
  rewrite H. reflexivity.
Qed.

Lemma firstn_S : forall {A : Type} (m : nat) (l : list A) (d : A),
  (m < length l)%nat -> firstn (S m) l = firstn m l ++ (nth m l d :: nil).
Proof.
  induction m; intros.
  - destruct l; simpl in H; try lia.
    simpl. reflexivity.
  - destruct l; simpl in H; try lia.
    change (firstn (S (S m)) (a :: l)) with (a :: firstn (S m) l).
    change (firstn (S m) (a :: l)) with (a :: firstn m l).
    change (nth (S m) (a :: l) d) with (nth m l d).
    rewrite (IHm l d) by lia.
    reflexivity.
Qed.

Lemma copy_prefix_nat_firstn : forall (m : nat) (l : list Z),
  (m <= length l)%nat -> copy_prefix_nat m l = firstn m l.
Proof.
  induction m as [| m IHm]; intros.
  - simpl. reflexivity.
  - destruct l as [| a l0].
    + simpl in H. lia.
    + change (copy_prefix_nat (S m) (a :: l0)) with (copy_prefix_nat m (a :: l0) ++ (Znth (Z.of_nat m) (a :: l0) 0 :: nil)).
      rewrite (firstn_S m (a :: l0) 0); try lia.
      assert (H0 : copy_prefix_nat m (a :: l0) = firstn m (a :: l0)).
      { refine (IHm (a :: l0) _).
        assert (length (a :: l0) = S (length l0)) by reflexivity.
        simpl in H. lia. }
      rewrite H0.
      unfold Znth.
      rewrite Nat2Z.id.
      reflexivity.
Qed.

Lemma copy_prefix_full : forall (n : Z) (l : list Z),
  n = Zlength l -> 0 <= n -> copy_prefix n l = l.
Proof.
  intros n l Hlen Hn.
  subst n.
  unfold copy_prefix.
  replace (Z.to_nat (Zlength l)) with (length l) by (rewrite Zlength_correct; rewrite Nat2Z.id; auto).
  rewrite copy_prefix_nat_firstn by lia.
  apply firstn_all2.
  lia.
Qed.

Lemma Znth_app_l : forall {A : Type} (n : Z) (l1 l2 : list A) (d : A),
  0 <= n < Zlength l1 -> Znth n (l1 ++ l2) d = Znth n l1 d.
Proof.
  intros.
  unfold Znth.
  rewrite app_nth1.
  2: { rewrite Zlength_correct in H. lia. }
  reflexivity.
Qed.

Lemma Znth_app_r : forall {A : Type} (n : Z) (l1 l2 : list A) (d : A),
  Zlength l1 <= n -> Znth n (l1 ++ l2) d = Znth (n - Zlength l1) l2 d.
Proof.
  intros.
  unfold Znth.
  rewrite app_nth2.
  2: { rewrite Zlength_correct in H. lia. }
  replace (Z.to_nat n - length l1)%nat with (Z.to_nat (n - Zlength l1)) by (rewrite Zlength_correct; lia).
  reflexivity.
Qed.

(** Properties of reverse_loop *)

Lemma reverse_loop_zero : forall (size : Z) (l : list Z),
  reverse_loop size 0 l = l.
Proof.
  intros.
  unfold reverse_loop.
  reflexivity.
Qed.

Lemma reverse_loop_step : forall (size i : Z) (l : list Z),
  0 <= i ->
  reverse_loop size (i + 1) l =
    replace_Znth (size - 1 - i) (Znth i (reverse_loop size i l) 0)
      (replace_Znth i (Znth (size - 1 - i) (reverse_loop size i l) 0)
        (reverse_loop size i l)).
Proof.
  intros.
  unfold reverse_loop.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  reflexivity.
Qed.

Lemma replace_nth_length : forall {A : Type} (n : nat) (a : A) (l : list A),
  length (replace_nth n l a) = length l.
Proof.
  intros A n a l.
  induction l as [|x xs IH] in n |- *; destruct n; simpl; auto.
Qed.

Lemma replace_Znth_Zlength : forall (n : Z) (a : Z) (l : list Z),
  Zlength (replace_Znth n a l) = Zlength l.
Proof.
  intros n a l.
  unfold replace_Znth.
  rewrite !Zlength_correct.
  rewrite (replace_nth_length (Z.to_nat n) a l).
  reflexivity.
Qed.

Lemma reverse_loop_Zlength : forall (size n : Z) (l : list Z),
  0 <= size -> Zlength l = size -> 0 <= n <= size / 2 ->
  Zlength (reverse_loop size n l) = size.
Proof.
  intros size n.
  apply (Znatlike_ind (fun n => forall l, 0 <= size -> Zlength l = size -> 0 <= n <= size / 2 -> Zlength (reverse_loop size n l) = size)).
  - intros n0 l H H0 H1 Hn0le.
    destruct H1 as [H1lo H1hi].
    assert (n0 = 0) by (apply Z.le_antisymm; lia).
    subst n0.
    rewrite reverse_loop_zero.
    auto.
  - intros n' Hn'ge IHn l H H0 H1.


    replace (Z.succ n') with (n' + 1) by lia.
    rewrite reverse_loop_step; auto.
    rewrite replace_Znth_Zlength.
    rewrite replace_Znth_Zlength.
    apply IHn; auto; lia.
Qed.

Local Ltac solve_bound :=
  try rewrite !replace_Znth_Zlength;
  match goal with H : Zlength (reverse_loop _ _ _) = _ |- _ => rewrite H end;
  first [ match goal with H : 0 <= _ < _ |- _ => apply H end
        | apply range_ri; auto
        | auto; lia ].

Lemma reverse_loop_nat_value : forall (size n : Z) (l : list Z) (j : Z),
  0 <= size -> Zlength l = size -> 0 <= n <= size / 2 -> 0 <= j < size ->
  Znth j (reverse_loop size n l) 0 =
    if Z.ltb j n then Znth (size - 1 - j) l 0
    else if Z.geb j (size - n) then Znth (size - 1 - j) l 0
    else Znth j l 0.
Proof.
  intros size n.
  apply (Znatlike_ind (fun n => forall l j, 0 <= size -> Zlength l = size -> 0 <= n <= size / 2 -> 0 <= j < size ->
    Znth j (reverse_loop size n l) 0 =
      if Z.ltb j n then Znth (size - 1 - j) l 0
      else if Z.geb j (size - n) then Znth (size - 1 - j) l 0
      else Znth j l 0)).
  - intros n0 Hn0le l j H H0 H1 H2.
    assert (n0 = 0) by lia.
    subst n0.
    rewrite reverse_loop_zero.
    replace (Z.ltb j 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (Z.geb j (size - 0)) with false by (symmetry; apply Z_geb_false_iff_lt; lia).
    reflexivity.
  - intros n' Hn'ge IHn l j H H0 H1 H2.
    assert (Hn'lt : n' < size / 2) by (apply Z_succ_le_lt; lia).
    assert (Hn'lt2 : n' < size) by (apply Z.lt_le_trans with (m := size / 2); auto; apply Z_div2_le_self; lia).
    assert (Hn'ri : 0 <= size - 1 - n') by (apply Z_succ_le_div2_mirror_pos; lia).
    assert (Hn'ne : n' <> size - 1 - n') by (apply reverse_loop_index_diff; lia).
    assert (Hlen : Zlength (reverse_loop size n' l) = size) by (apply reverse_loop_Zlength; auto; split; auto; lia).
    replace (Z.succ n') with (n' + 1) by lia;
    rewrite reverse_loop_step; auto.
    destruct (Z.eq_dec j n') as [Hjn | Hjn].
    + subst j.
      rewrite Znth_replace_Znth_Diff; [ | solve_bound | solve_bound | intro; apply Hn'ne; symmetry; auto ].
      rewrite Znth_replace_Znth_Same; [ | solve_bound ].
      rewrite IHn; auto.
      replace (Z.ltb n' n') with false by (symmetry; apply Z.ltb_ge; lia).
      replace (Z.geb n' (size - n')) with false by (symmetry; apply Z_geb_false_iff_lt; lia).
      reflexivity.
    + destruct (Z.eq_dec j (size - 1 - n')) as [Hjri | Hjri].
      * subst j.
        rewrite Znth_replace_Znth_Diff; [ | solve_bound | solve_bound | intro; apply Hn'ne; symmetry; auto ].
        rewrite Znth_replace_Znth_Same; [ | solve_bound ].
        rewrite IHn; auto.
        replace (Z.ltb n' n') with false by (symmetry; apply Z.ltb_ge; lia).
        replace (Z.geb n' (size - n')) with false by (symmetry; apply Z_geb_false_iff_lt; lia).
        reflexivity.
      * rewrite Znth_replace_Znth_Diff; [ | solve_bound | solve_bound | intro; apply Hjri; symmetry; auto ].
        rewrite Znth_replace_Znth_Diff; [ | solve_bound | solve_bound | intro; apply Hjn; symmetry; auto ].
        rewrite IHn; auto.
        destruct (Z.ltb j n') eqn:E1.
        { replace (Z.ltb j (n' + 1)) with true by (apply Z.ltb_lt; apply Z.ltb_lt in E1; lia).
          replace (Z.geb j (size - (n' + 1))) with false by (symmetry; apply Z_geb_false_iff_lt; apply Z.ltb_lt in E1; lia).
          reflexivity. }
        { replace (Z.ltb j (n' + 1)) with false by (symmetry; apply Z.ltb_ge; apply Z.ltb_ge in E1; lia).
          destruct (Z.geb j (size - n')) eqn:E2.
          { replace (Z.geb j (size - (n' + 1))) with true by (apply Z.geb_le; apply Z.geb_le in E2; lia).
            reflexivity. }
          { replace (Z.geb j (size - (n' + 1))) with false by (symmetry; apply Z_geb_false_iff_lt; apply Z_geb_false_iff_lt in E2; lia).
            reflexivity. }
        }
Qed.

Lemma Znth_rev : forall (l : list Z) (j : Z),
  0 <= j < Zlength l ->
  Znth j (rev l) 0 = Znth (Zlength l - 1 - j) l 0.
Proof.
  intros.
  unfold Znth.
  rewrite Zlength_correct in H.
  rewrite nth_rev.
  2: { lia. }
  replace (length l - S (Z.to_nat j))%nat with (Z.to_nat (Zlength l - 1 - j)).
  2: { rewrite Zlength_correct. lia. }
  reflexivity.
Qed.

Lemma reverse_loop_half : forall (size : Z) (l : list Z),
  0 <= size -> Zlength l = size -> reverse_loop size (size / 2) l = rev l.
Proof.
  intros.
  assert (Hlen : Zlength (reverse_loop size (size / 2) l) = Zlength (rev l)).
  { rewrite reverse_loop_Zlength; auto; try lia.
    rewrite Zlength_rev. auto. }
  apply Znth_eq_ext.
  - auto.
  - intros j Hj.
    rewrite Hlen in Hj.
    rewrite reverse_loop_nat_value; auto; try lia.
    rewrite Znth_rev; auto.
    replace (Z.ltb j (size / 2)) with (if Z_lt_ge_dec j (size / 2) then true else false).
    2: { destruct (Z_lt_ge_dec j (size / 2)); apply Z.ltb_lt || apply Z.ltb_ge; auto. }
    destruct (Z_lt_ge_dec j (size / 2)) as [Hlt | Hge].
    + reflexivity.
    + replace (Z.geb j (size - size / 2)) with true.
      2: { apply Z.geb_le. lia. }
      replace (size - 1 - j) with (Zlength l - 1 - j) by lia.
      reflexivity.
Qed.
(** Sorted and Permutation properties *)

Lemma sorted_rev : forall (l : list Z),
  Sorted Z.le l -> Sorted Z.ge (rev l).
Proof.
  intros.
  apply Sorted_rev.
  intros x y Hxy.
  unfold Z.ge.
  lia.
Qed.

Lemma Permutation_rev : forall (l : list Z),
  Permutation l (rev l).
Proof.
  apply Permutation_rev.
Qed.

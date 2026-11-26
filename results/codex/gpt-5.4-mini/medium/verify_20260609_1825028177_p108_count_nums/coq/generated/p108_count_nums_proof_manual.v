Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260609_1825028177_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Zabs x_pre).
    symmetry.
    apply Z.abs_eq.
    lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Zabs x_pre).
    symmetry.
    apply Z.abs_neq.
    lia.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  intros n_size_pre n_pre input_l num i.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  split_pures.
  subst.
  unfold problem_108_spec, count_nums_prefix, count_nums_impl in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hi : i = Zlength input_l) by lia.
  subst i.
  rewrite sublist_self in * by lia.
  split; [assumption | exact Hheap].
Qed.

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  subst.
  match goal with
  | Hprefix : count_nums_prefix i input_l num |- _ =>
      unfold count_nums_prefix in Hprefix;
      destruct Hprefix as [Hprefix_range Hprefix_eq];
      subst num
  end.
  assert (Hnum_le : count_nums_impl (sublist 0 i input_l) <= i).
  {
    unfold count_nums_impl.
    assert (Hlen : forall l : list Z,
              (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) l)
               <= length l)%nat).
    {
      intro l.
      induction l as [|a l IH]; simpl.
      - lia.
      - destruct (Z.gtb (sum_digits a) 0) eqn:Hcase; simpl.
        + apply le_n_S. exact IH.
        + eapply Nat.le_trans; [exact IH | apply le_S, le_n].
    }
    specialize (Hlen (sublist 0 i input_l)).
    apply Nat2Z.inj_le in Hlen.
    replace (Z.of_nat (length (sublist 0 i input_l))) with i in Hlen.
    2:{
      rewrite <- Zlength_correct.
      rewrite Zlength_sublist by lia.
      lia.
    }
    exact Hlen.
  }
  split.
  - assert (Hstep : count_nums_impl (sublist 0 i input_l) + 1 <= i + 1).
    { apply Z.add_le_mono_r. exact Hnum_le. }
    assert (Hi1 : i + 1 <= INT_MAX) by lia.
    lia.
  - assert (Hnonneg : 0 <= count_nums_impl (sublist 0 i input_l)).
    { unfold count_nums_impl. apply Zle_0_nat. }
    exact Hnonneg.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  intros n_size_pre n_pre input_l w sum num i.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  subst.
  match goal with
  | Hstate : digit_scan_state (Zabs (Znth i input_l 0)) w sum |- _ =>
      unfold digit_scan_state in Hstate;
      destruct Hstate as [Horig [fuel Hstate]];
      destruct Hstate as [Hcurrent [Hpow [Hsum [Hsum_le Hsig]]]]
  end.
  assert (Hmod : 0 <= w % 10 < 10) by (apply Z.mod_pos_bound; lia).
  lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  intros n_size_pre n_pre input_l w sum num i.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  subst.
  match goal with
  | Hstate : digit_scan_state (Zabs (Znth i input_l 0)) w sum |- _ =>
      unfold digit_scan_state in Hstate;
      destruct Hstate as [Horig [fuel Hstate]];
      destruct Hstate as [Hcurrent [Hpow [Hsum [Hsum_le Hsig]]]]
  end.
  lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  intros n_size_pre n_pre input_l w sum num i.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  subst.
  match goal with
  | Hprefix : count_nums_prefix i input_l num |- _ =>
      unfold count_nums_prefix in Hprefix;
      destruct Hprefix as [Hprefix_range Hprefix_eq];
      subst num
  end.
  assert (Hnum_le : count_nums_impl (sublist 0 i input_l) <= i).
  {
    unfold count_nums_impl.
    assert (Hlen : forall l : list Z,
              (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) l)
               <= length l)%nat).
    {
      intro l.
      induction l as [|a l IH]; simpl.
      - lia.
      - destruct (Z.gtb (sum_digits a) 0) eqn:Hcase; simpl.
        + apply le_n_S. exact IH.
        + eapply Nat.le_trans; [exact IH | apply le_S, le_n].
    }
    specialize (Hlen (sublist 0 i input_l)).
    apply Nat2Z.inj_le in Hlen.
    replace (Z.of_nat (length (sublist 0 i input_l))) with i in Hlen.
    2:{
      rewrite <- Zlength_correct.
      rewrite Zlength_sublist by lia.
      lia.
    }
    exact Hlen.
  }
  lia.
Qed.

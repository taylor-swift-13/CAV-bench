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
From SimpleC.EE.CAV.verify_20260722_02391531585_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
  match goal with
  | H : pile_int_range ?n, H0 : ?m = ?n, H1 : 0 <= ?i, H2 : ?i < ?m |- _ =>
    unfold pile_int_range in H;
    specialize (H i);
    assert (0 <= i /\ i < n) as Hir by (split; [exact H1 | rewrite <- H0; exact H2]);
    specialize (H Hir);
    destruct H as [Hlo Hhi];
    lia
  end.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
  match goal with
  | H : pile_int_range ?n, H0 : ?m = ?n, H1 : 0 <= ?i, H2 : ?i < ?m, H3 : 1 <= ?n |- _ =>
    unfold pile_int_range in H;
    specialize (H i);
    assert (0 <= i /\ i < n) as Hir by (split; [exact H1 | rewrite <- H0; exact H2]);
    specialize (H Hir);
    destruct H as [Hlo Hhi];
    lia
  end.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  match goal with
  | H : n_pre = n0 |- _ => rewrite H
  | H : n0 = n_pre |- _ => rewrite <- H
  end.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel ((( &( "n" ) )) # Int |-> n0).
  - split_pures; dump_pre_spatial;
    first [ lia | reflexivity | assumption | (compute; reflexivity) | (intros k Hk; lia) ].
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists (l_2 ++ (n0 + 2 * i) :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (l_2 ++ (n0 + 2 * i) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with H : Zlength l_2 = i |- _ => rewrite H; lia end.
    + dump_pre_spatial. intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        match goal with H : forall k : Z, _ -> Znth _ _ _ = _ |- _ =>
          apply H; lia
        end.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        match goal with H : Zlength l_2 = i |- _ =>
          rewrite H; rewrite Z.sub_diag; simpl; reflexivity
        end.
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  Exists l n0 data_2.
  assert (Hi : i = n0) by lia.
  rewrite Hi.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n0 l).
  replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
  replace (n0 - 0) with n0 by lia.
  split_pure_spatial.
  - cancel (IntArray.full data_2 n0 l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      apply list_eq_nth with (d := 0%Z).
      * unfold make_pile.
        rewrite length_map, Zseq_length.
        assert (HZ : Z.of_nat (length l) = n0).
        { match goal with H : Zlength l = i |- _ => rewrite Zlength_correct in H end.
          lia. }
        rewrite <- HZ.
        rewrite Nat2Z.id.
        reflexivity.
      * intros m Hm.
        unfold make_pile.
        assert (HZ : Z.of_nat (length l) = n0).
        { match goal with H : Zlength l = i |- _ => rewrite Zlength_correct in H end.
          lia. }
        assert (Hm_seq : (m < Z.to_nat n0)%nat).
        { rewrite <- HZ. rewrite Nat2Z.id. exact Hm. }
        assert (HLHS : nth m l 0%Z = n0 + 2 * Z.of_nat m).
        { assert (Heq : Znth (Z.of_nat m) l 0%Z = nth m l 0%Z).
          { unfold Znth. rewrite Nat2Z.id. reflexivity. }
          rewrite <- Heq.
          match goal with H : forall k : Z, _ -> Znth k l _ = _ |- _ =>
            apply H; split; lia
          end. }
        assert (HRHS : nth m (map (fun j => n0 + 2 * j) (Zseq 0 (Z.to_nat n0))) 0%Z = n0 + 2 * Z.of_nat m).
        { set (f := fun j : Z => n0 + 2 * j).
          rewrite (@nth_indep Z (map f (Zseq 0 (Z.to_nat n0))) m 0%Z (f 0%Z))
            by (rewrite length_map, Zseq_length; exact Hm_seq).
          rewrite map_nth.
          rewrite Zseq_nth by exact Hm_seq.
          unfold f. simpl. lia. }
        rewrite HLHS, HRHS. reflexivity.
    + dump_pre_spatial.
      unfold problem_100_spec.
      split; [ lia | split; [ lia | intros k Hk;
        match goal with H : forall k : Z, _ -> Znth k l _ = _ |- _ =>
          apply H; split; lia
        end ] ].
Qed.

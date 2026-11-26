Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260719_151655148_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p096_count_up_to.
Local Open Scope sac.

Lemma proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Proof.
  pre_process.
  Exists 0.
  Exists retval_2.
  Exists nil.
  entailer!.
  - sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 n_pre).
    + cancel.
    + lia.
  - unfold count_up_to_state; repeat split; simpl; try lia; try reflexivity; try constructor; try (intros ? H; contradiction).
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Proof.
  pre_process.
  repeat split_pures.
  - dump_pre_spatial. left. lia.
  - dump_pre_spatial.
    unfold count_up_to_state in H9.
    destruct H9 as [Hlower [Hlen [Hall _]]].
    assert (Hj : 0 <= j < Zlength output_l) by (rewrite <- H6; lia).
    assert (HIn : In (Znth j output_l 0) output_l).
    {
      unfold Znth.
      apply nth_In.
      replace (length output_l) with (Z.to_nat (Zlength output_l)).
      - apply Z2Nat.inj_lt; lia.
      - rewrite Zlength_correct. rewrite Nat2Z.id. reflexivity.
    }
    destruct (Hall _ HIn) as [_ Hprime].
    pose proof (prime_ge_2 _ Hprime) as Hge.
    replace (j - 0) with j by lia.
    lia.
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Proof.
  pre_process.
  repeat split_pures.
  - dump_pre_spatial. left. lia.
  - dump_pre_spatial.
    unfold count_up_to_state in H10.
    destruct H10 as [Hlower [Hlen [Hall _]]].
    assert (Hj : 0 <= j < Zlength output_l) by (rewrite <- H7; lia).
    assert (HIn : In (Znth j output_l 0) output_l).
    {
      unfold Znth.
      apply nth_In.
      replace (length output_l) with (Z.to_nat (Zlength output_l)).
      - apply Z2Nat.inj_lt; lia.
      - rewrite Zlength_correct. rewrite Nat2Z.id. reflexivity.
    }
    destruct (Hall _ HIn) as [_ Hprime].
    pose proof (prime_ge_2 _ Hprime) as Hge.
    replace (j - 0) with j by lia.
    lia.
Qed.

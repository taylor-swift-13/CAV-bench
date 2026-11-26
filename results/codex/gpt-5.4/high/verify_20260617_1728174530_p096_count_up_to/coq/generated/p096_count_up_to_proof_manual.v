Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_1728174530_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p096_count_up_to.
Local Open Scope sac.

Lemma proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Proof.
  pre_process.
  assert (Hjrange: 0 <= j_v < Zlength out_l) by lia.
  assert (Hin: In (Znth j_v out_l 0) out_l).
  { unfold Znth.
    apply nth_In.
    rewrite Zlength_correct in Hjrange.
    lia. }
  match goal with
  | Hcnt: count_up_to_state i out_l |- _ =>
      let Hall := fresh "Hall" in
      unfold count_up_to_state in Hcnt;
      destruct Hcnt as (_ & _ & Hall & _ & _ & _);
      specialize (Hall _ Hin);
      destruct Hall as [Hge _]
  end.
  andp_cancel.
  - replace (j_v - 0) with j_v by lia. lia.
  - replace (j_v - 0) with j_v by lia. right. lia.
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Proof.
  pre_process.
  assert (Hjrange: 0 <= j_v < Zlength out_l) by lia.
  assert (Hin: In (Znth j_v out_l 0) out_l).
  { unfold Znth.
    apply nth_In.
    rewrite Zlength_correct in Hjrange.
    lia. }
  match goal with
  | Hcnt: count_up_to_state i out_l |- _ =>
      let Hall := fresh "Hall" in
      unfold count_up_to_state in Hcnt;
      destruct Hcnt as (_ & _ & Hall & _ & _ & _);
      specialize (Hall _ Hin);
      destruct Hall as [Hge _]
  end.
  andp_cancel.
  - replace (j_v - 0) with j_v by lia. lia.
  - replace (j_v - 0) with j_v by lia. right. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  Exists (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold count_up_to_state.
    split.
    + lia.
    + split.
      * rewrite Zlength_nil. lia.
      * split.
        { intros p Hp. inversion Hp. }
        split.
        { intros p Hp Hprime. lia. }
        split; constructor.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_2 : p096_count_up_to_entail_wit_2.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold prime_test_state.
    repeat split; try lia.
    + intros _. intros k Hk.
      lia.
    + intros Habs.
      exfalso; lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3 : p096_count_up_to_entail_wit_3.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_1 : p096_count_up_to_entail_wit_4_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold prime_test_state in H13.
    destruct H13 as ((Hj0 & Hjlen) & (Hisp0 & Hisp1) & Hkeep & Hbad).
    unfold prime_test_state.
    repeat split; try lia.
    + intros Hz k Hk Hdiv.
      destruct (Z_lt_ge_dec k j_v).
      * apply Hkeep; try assumption; lia.
      * assert (k = j_v) by lia.
        subst k.
        rewrite Z.sub_diag in *.
        assumption.
    + intros Hzero.
      exists j_v.
      repeat split; try lia.
      rewrite Z.sub_diag.
      split; assumption.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_2 : p096_count_up_to_entail_wit_4_2.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold prime_test_state in H13.
    destruct H13 as ((Hj0 & Hjlen) & (Hisp0 & Hisp1) & Hkeep & Hbad).
    unfold prime_test_state.
    repeat split; try lia.
    + intros Hnz k Hk Hdiv.
      destruct (Z_lt_ge_dec k j_v).
      * apply Hkeep; try assumption; lia.
      * assert (k = j_v) by lia.
        subst k.
        rewrite Z.sub_diag in *.
        assumption.
    + intros Hzero.
      apply Hbad in Hzero.
      destruct Hzero as (k & Hk & Hdiv & Hmod).
      exists k.
      repeat split; try lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_5_1 : p096_count_up_to_entail_wit_5_1.
Proof.
  pre_process.
  right.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_5_2 : p096_count_up_to_entail_wit_5_2.
Proof.
  pre_process.
  left.
  Exists out_l_2, output_size_2.
  split_pure_spatial.
  - cancel.
  - split_pures; lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_6_1 : p096_count_up_to_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_6_2 : p096_count_up_to_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_7_1 : p096_count_up_to_entail_wit_7_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons i nil)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + lia.
    + lia.
    + intros Hz. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_7_2 : p096_count_up_to_entail_wit_7_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons i nil)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + lia.
    + lia.
    + intros Hz. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_8_1 : p096_count_up_to_entail_wit_8_1.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_8_3 : p096_count_up_to_entail_wit_8_3.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_8_4 : p096_count_up_to_entail_wit_8_4.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_9_1 : p096_count_up_to_entail_wit_9_1.
Proof.
  pre_process.
  repeat match goal with
  | H: count_up_to_state _ _ |- _ =>
      unfold count_up_to_state in H;
      destruct H as (? & ? & ? & ? & ? & ?)
  end.
  assert (Hi: i = n_pre) by lia.
  subst i.
  right.
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold problem_96_spec.
    repeat split; try assumption.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_9_2 : p096_count_up_to_entail_wit_9_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  left.
  Exists (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold problem_96_spec.
    repeat split; try constructor; try lia.
    + intros p Hp. inversion Hp.
    + intros p Hp Hprime.
      exfalso.
      pose proof (prime_ge_2 _ Hprime).
      lia.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Proof.
  pre_process.
  Exists data_2, out_l, output_size_2.
  cancel.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_2 : p096_count_up_to_return_wit_2.
Proof.
  pre_process.
  Exists data_2, out_l, output_size_2.
  cancel.
Qed.

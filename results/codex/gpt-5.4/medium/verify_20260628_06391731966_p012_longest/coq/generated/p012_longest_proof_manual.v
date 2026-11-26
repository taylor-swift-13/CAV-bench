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
From SimpleC.EE.CAV.verify_20260628_06391731966_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260628_06391731966_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold longest_prefix_z_12.
    destruct PreH4 as [Hlen _].
    rewrite Hlen.
    split; [lia|].
    left.
    repeat split; lia.
Qed.

Lemma proof_of_longest_entail_wit_2_1_split_goal_spatial : longest_entail_wit_2_1_split_goal_spatial.
Proof.
  intros strings_size_pre rows best_idx best i len_v row_ptr_2 __default__List_Z
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13.
  destruct PreH6 as [Hrows_len _].
  assert (HZnth: Znth i rows __default__List_Z = Znth i rows nil).
  { apply Znth_indep. lia. }
  rewrite HZnth.
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_2_1 : longest_entail_wit_2_1.
Proof.
  right.
  exact proof_of_longest_entail_wit_2_1_split_goal_spatial.
Qed.

Lemma proof_of_longest_entail_wit_2_2_split_goal_spatial : longest_entail_wit_2_2_split_goal_spatial.
Proof.
  intros strings_size_pre rows best_idx best i len_v cur_v row_ptr_2 __default__List_Z
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13.
  destruct PreH6 as [Hrows_len _].
  assert (HZnth: Znth i rows __default__List_Z = Znth i rows nil).
  { apply Znth_indep. lia. }
  rewrite HZnth.
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_2_2 : longest_entail_wit_2_2.
Proof.
  right.
  exact proof_of_longest_entail_wit_2_2_split_goal_spatial.
Qed.

Lemma proof_of_longest_entail_wit_3_split_goal_spatial : longest_entail_wit_3_split_goal_spatial.
Proof.
  intros strings_size_pre rows row_ptr i best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  destruct PreH5 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [Hrow [_ _]].
  unfold store_string.
  rewrite Hrow.
  replace (string_length (row_payload_z_12 (Znth i rows nil)) + 1)
    with (Zlength (Znth i rows nil)).
  2:{
    rewrite Hrow.
    unfold string_length, row_payload_z_12, c_string.
    rewrite Zlength_app.
    simpl.
    lia.
  }
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  right.
  exact proof_of_longest_entail_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_longest_entail_wit_4_split_goal_1 : longest_entail_wit_4_split_goal_1.
Proof.
  intros strings_size_pre rows i best best_idx retval
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  unfold row_len_z_12.
  subst retval.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Proof.
  right.
  intros strings_size_pre rows i best best_idx retval
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_5_split_goal_spatial : longest_entail_wit_5_split_goal_spatial.
Proof.
  intros strings_size_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  destruct PreH5 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [Hrow [_ _]].
  rewrite Hrow.
  replace (string_length (row_payload_z_12 (c_string (row_payload_z_12 (Znth i rows nil)))) + 1)
    with (Zlength (Znth i rows nil)).
  2:{
    unfold row_payload_z_12, string_length, c_string.
    rewrite Zlength_app.
    simpl.
    lia.
  }
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Proof.
  right.
  exact proof_of_longest_entail_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_longest_entail_wit_6_1_split_goal_1 : longest_entail_wit_6_1_split_goal_1.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  destruct PreH6 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [_ [_ Hlt]].
  subst len.
  unfold row_len_z_12.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_6_1_split_goal_2 : longest_entail_wit_6_1_split_goal_2.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  subst len.
  unfold row_len_z_12.
  apply string_length_nonneg.
Qed.

Lemma proof_of_longest_entail_wit_6_1_split_goal_3 : longest_entail_wit_6_1_split_goal_3.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  subst len.
  unfold longest_prefix_z_12 in *.
  destruct PreH11 as [[Hi_lo Hi_hi] [Hbase | Hstep]].
  - destruct Hbase as [Hi0 [Hidx Hbest]].
    subst i best_idx best.
    exfalso.
    unfold row_len_z_12 in PreH2.
    pose proof (string_length_nonneg (row_payload_z_12 (Znth 0 rows nil))).
    lia.
  - destruct Hstep as [Hi_pos [[Hidx_lo Hidx_hi] [Hbest_eq [Hmax Hfirst]]]].
    split; [lia|].
    right.
    repeat split.
    + lia.
    + lia.
    + exact Hbest_eq.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [-> | Hneq].
      * lia.
      * assert (0 <= j < i) by lia.
        specialize (Hmax j H).
        lia.
    + intros j Hj.
      assert (0 <= j < i) by lia.
      specialize (Hmax j H).
      lia.
Qed.

Lemma proof_of_longest_entail_wit_6_1_split_goal_spatial : longest_entail_wit_6_1_split_goal_spatial.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_6_1 : longest_entail_wit_6_1.
Proof.
  right.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_6_2_split_goal_1 : longest_entail_wit_6_2_split_goal_1.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  destruct PreH6 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [_ [_ Hlt]].
  subst len.
  unfold row_len_z_12.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_6_2_split_goal_2 : longest_entail_wit_6_2_split_goal_2.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  subst len.
  unfold row_len_z_12.
  apply string_length_nonneg.
Qed.

Lemma proof_of_longest_entail_wit_6_2_split_goal_3 : longest_entail_wit_6_2_split_goal_3.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  subst len.
  unfold longest_prefix_z_12 in *.
  destruct PreH11 as [[Hi_lo Hi_hi] [Hbase | Hstep]].
  - destruct Hbase as [Hi0 [Hidx Hbest]].
    subst i best_idx best.
    split; [lia|].
    right.
    repeat split.
    + lia.
    + lia.
    + reflexivity.
    + intros j Hj.
      assert (j = 0) by lia.
      subst j.
      lia.
    + intros j Hj.
      lia.
  - destruct Hstep as [Hi_pos [[Hidx_lo Hidx_hi] [Hbest_eq [Hmax Hfirst]]]].
    split; [lia|].
    right.
    repeat split.
    + lia.
    + lia.
    + reflexivity.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [-> | Hneq].
      * lia.
      * assert (0 <= j < i) by lia.
        specialize (Hmax j H).
        lia.
    + intros j Hj.
      assert (0 <= j < i) by lia.
      specialize (Hmax j H).
      lia.
Qed.

Lemma proof_of_longest_entail_wit_6_2_split_goal_spatial : longest_entail_wit_6_2_split_goal_spatial.
Proof.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_6_2 : longest_entail_wit_6_2.
Proof.
  right.
  intros strings_size_pre strings_pre rows row_ptr i len best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_8_split_goal_1 : longest_entail_wit_8_split_goal_1.
Proof.
  intros strings_size_pre rows best_idx best i len_v
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12.
  assert (Heq : i = strings_size_pre) by lia.
  subst i.
  exact PreH9.
Qed.

Lemma proof_of_longest_entail_wit_8_split_goal_2 : longest_entail_wit_8_split_goal_2.
Proof.
  intros strings_size_pre rows best_idx best i len_v
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12.
  unfold longest_prefix_z_12 in PreH9.
  assert (Heq : i = strings_size_pre) by lia.
  subst i.
  destruct PreH9 as [_ [Hbase | Hstep]].
  - lia.
  - destruct Hstep as [_ [[Hidx_lo Hidx_hi] _]].
    lia.
Qed.

Lemma proof_of_longest_entail_wit_8_split_goal_3 : longest_entail_wit_8_split_goal_3.
Proof.
  intros strings_size_pre rows best_idx best i len_v
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12.
  unfold longest_prefix_z_12 in PreH9.
  assert (Heq : i = strings_size_pre) by lia.
  subst i.
  destruct PreH9 as [_ [Hbase | Hstep]].
  - lia.
  - destruct Hstep as [_ [[Hidx_lo Hidx_hi] _]].
    lia.
Qed.

Lemma proof_of_longest_entail_wit_8 : longest_entail_wit_8.
Proof.
  right.
  intros strings_size_pre rows best_idx best i len_v
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12.
  entailer!.
Qed.

Lemma proof_of_longest_return_wit_1 : longest_return_wit_1.
Proof. Admitted. 

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  left.
  intros strings_size_pre strings_pre rows PreH1 PreH2 PreH3 PreH4 PreH5.
  destruct PreH4 as [Hlen _].
  apply Zlength_nil_inv in Hlen.
  subst rows.
  entailer!.
  unfold problem_12_spec_none_z, problem_12_spec, rows_to_strings_z.
  simpl.
  left; auto.
Qed.

Lemma proof_of_longest_partial_solve_wit_1_pure_split_goal_1 : longest_partial_solve_wit_1_pure_split_goal_1.
Proof.
  intros strings_size_pre strings_pre rows len_v row_ptr i best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  destruct PreH15 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [_ [Hvalid _]].
  entailer!.
Qed.

Lemma proof_of_longest_partial_solve_wit_1_pure_split_goal_2 : longest_partial_solve_wit_1_pure_split_goal_2.
Proof.
  intros strings_size_pre strings_pre rows len_v row_ptr i best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  destruct PreH15 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [_ [_ Hlt]].
  entailer!.
Qed.

Lemma proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Proof.
  right.
  intros strings_size_pre strings_pre rows len_v row_ptr i best best_idx
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  destruct PreH15 as [_ Hwf].
  specialize (Hwf i).
  assert (Hrange : 0 <= i < strings_size_pre) by lia.
  specialize (Hwf Hrange).
  destruct Hwf as [_ [Hvalid Hlt]].
  entailer!.
Qed.

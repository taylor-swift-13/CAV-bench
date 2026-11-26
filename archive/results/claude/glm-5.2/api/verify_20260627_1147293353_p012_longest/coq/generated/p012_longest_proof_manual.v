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
From SimpleC.EE.CAV.verify_20260627_1147293353_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260627_1147293353_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Ltac close_pures :=
  try dump_pre_spatial; try lia; try nia; try reflexivity; try assumption; try auto.

Ltac row_facts :=
  match goal with
  | Hwf : rows_well_formed_12 ?rows ?n,
    Hi1 : 0 <= ?k, Hi2 : ?k < ?n |- _ =>
      pose proof (rows_well_formed_12_row rows n k Hwf ltac:(lia)) as [Hrow [Hvalid [Hlt Hlen]]]
  end.

Lemma proof_of_longest_entail_wit_1_split_goal_1 : longest_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  pre_process_default.
  split_pure_spatial.
  - entailer!.
  - split_pures; close_pures; try (apply longest_prefix_z_12_initial).
Qed.

Lemma proof_of_longest_entail_wit_2_split_goal_spatial : longest_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)).
    entailer!.
    all: close_pures.
Qed.

Lemma proof_of_longest_entail_wit_3_split_goal_1 : longest_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_3_split_goal_2 : longest_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_longest_entail_wit_3_split_goal_spatial : longest_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  pre_process_default.
  row_facts.
  split_pure_spatial.
  - unfold store_string. rewrite <- Hrow, <- Hlen. entailer!.
  - split_pures; close_pures.
Qed.

Lemma proof_of_longest_entail_wit_4_1_split_goal_1 : longest_entail_wit_4_1_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_4_1_split_goal_spatial : longest_entail_wit_4_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_longest_entail_wit_4_1 : longest_entail_wit_4_1.
Proof.
  pre_process_default.
  row_facts.
  split_pure_spatial.
  - unfold store_string in *. rewrite <- Hrow, <- Hlen in *.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
  - split_pures; try close_pures.
    apply (longest_prefix_z_12_step_update rows i best_idx best retval).
    + exact PreH11.
    + destruct PreH9 as [Hlr _]. lia.
    + unfold row_len_z_12. exact PreH2.
    +lia.
Qed.

Lemma proof_of_longest_entail_wit_4_2_split_goal_1 : longest_entail_wit_4_2_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_4_2_split_goal_spatial : longest_entail_wit_4_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_longest_entail_wit_4_2 : longest_entail_wit_4_2.
Proof.
  pre_process_default.
  row_facts.
  split_pure_spatial.
  - unfold store_string in *. rewrite <- Hrow, <- Hlen in *.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
  - split_pures; try close_pures.
    apply (longest_prefix_z_12_step_keep rows i best_idx best retval).
    + exact PreH11.
    + destruct PreH9 as [Hlr _]. lia.
    + unfold row_len_z_12. exact PreH2.
    + exact PreH1.
Qed.

Lemma proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Proof.
  pre_process_default.
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  pose proof (longest_prefix_z_12_nonempty_bounds rows strings_size_pre best_idx best
    PreH9 ltac:(lia)) as [Hb1 Hb2].
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre best_idx strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth best_idx rows nil)) (Znth best_idx rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth best_idx rows nil))
        (Znth best_idx rows nil)).
    entailer!.
    assert (Hlr : Zlength rows = strings_size_pre) by (destruct PreH7 as [Hlr _]; exact Hlr).
    subst strings_size_pre.
    apply (longest_prefix_z_12_final_spec rows best_idx best).
    * exact PreH7.
    * exact PreH8.
    * exact PreH4.
    * exact PreH9.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  pre_process_default.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures; try close_pures.
    apply problem_12_spec_none_z_intro.
    destruct PreH4 as [Hlr _]. lia.
Qed.

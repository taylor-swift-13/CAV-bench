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
From SimpleC.EE.CAV.verify_20260623_135038v_p014_all_prefixes Require Import p014_all_prefixes_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260623_135038v_p014_all_prefixes.p014_all_prefixes.
Local Open Scope sac.

Lemma proof_of_copy_prefix_safety_wit_2 : copy_prefix_safety_wit_2.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_copy_prefix_entail_wit_1 : copy_prefix_entail_wit_1.
Proof.
  pre_process_default.
  sep_apply (CharArray.undef_full_to_undef_seg dst_pre (count_pre + 2)).
  entailer!.
Qed.

Lemma proof_of_copy_prefix_entail_wit_2 : copy_prefix_entail_wit_2.
Proof.
  pre_process_default.
  assert (Hnth : Znth j (app l (cons 0 nil)) 0 = Znth j l 0).
  { rewrite app_Znth1; lia. }
  assert (Hsub :
    sublist 0 (j + 1) l = sublist 0 j l ++ Znth j l 0 :: nil).
  { rewrite (sublist_split 0 (j + 1) j l) by lia.
    rewrite (sublist_single 0 j l) by lia.
    reflexivity. }
  rewrite Hsub.
  rewrite <- Hnth.
  entailer!.
Qed.

Lemma proof_of_copy_prefix_return_wit_1 : copy_prefix_return_wit_1.
Proof.
  pre_process_default.
  assert (j = count_pre + 1) by lia.
  subst j.
  entailer!.
Qed.

Lemma proof_of_p014_all_prefixes_safety_wit_2 : p014_all_prefixes_safety_wit_2.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_1 : p014_all_prefixes_entail_wit_1.
Proof.
  pre_process_default.
  replace (sublist 0 0 l) with (@nil Z) by reflexivity.
  unfold store_all_prefixes, store_prefix_strings.
  Exists (@nil Z).
  sep_apply (PtrArray.undef_full_to_undef_seg retval retval_2).
  entailer!.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_2 : p014_all_prefixes_entail_wit_2.
Proof.
  pre_process_default.
  assert (Hsub :
    sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity. }
  assert (Hall :
    all_prefixes_model (sublist 0 (i + 1) l) =
    all_prefixes_model (sublist 0 i l) ++ sublist 0 (i + 1) l :: nil).
  {
    rewrite Hsub.
    clear Hsub.
    induction (sublist 0 i l) as [|a tl IH]; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  unfold store_all_prefixes at 1.
  Intros ptrs.
  Exists (ptrs ++ retval :: nil).
  rewrite Hall.
  sep_apply (PtrArray.full_to_seg res i ptrs).
  sep_apply (PtrArray.seg_single res i retval).
  sep_apply (PtrArray.seg_merge_to_full res 0 i (i + 1) ptrs (retval :: nil)); try lia.
  entailer!.
Qed.

Lemma proof_of_p014_all_prefixes_return_wit_1 : p014_all_prefixes_return_wit_1.
Proof.
  pre_process_default.
  assert (i = n) by lia.
  subst i.
  rewrite (sublist_self l n) by lia.
  entailer!.
Qed.

Lemma proof_of_p014_all_prefixes_partial_solve_wit_3_pure : p014_all_prefixes_partial_solve_wit_3_pure.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_p014_all_prefixes_partial_solve_wit_5_pure : p014_all_prefixes_partial_solve_wit_5_pure.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

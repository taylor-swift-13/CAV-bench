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
From SimpleC.EE.CAV.verify_20260623_1722322733_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Require Import Coq.micromega.Lia.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process_default.
  Exists nil l.
  entailer!.
  { unfold list_not_contains. intros Hin. inversion Hin. }
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process_default.
  destruct l2_2 as [|h t] eqn:Hl2_2.
  { exfalso.
    assert (Zlength l = n_pre) by (apply IntArray.seg_Zlength; auto).
    rewrite H3 in H. rewrite Zlength_app in H. rewrite H4 in H.
    simpl in H. lia. }
  Exists (l1_2 ++ h :: nil) t.
  entailer!.
  { lia. }
  { rewrite <- H3. rewrite app_assoc. simpl. auto. }
  { rewrite Zlength_app. simpl. rewrite H4. lia. }
  { unfold list_not_contains.
    unfold list_not_contains in H5.
    intros Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin1 | Hin2].
    - apply H5. auto.
    - inversion Hin2. subst. apply H. auto. inversion H6. }
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process_default.
  assert (Hi: i = n_pre) by lia.
  assert (Hlen: Zlength l1 = Zlength l) by (rewrite H1; rewrite Hi; auto).
  assert (Hl2nil: l2 = nil).
  { rewrite H2 in Hlen. rewrite Zlength_app in Hlen. lia. }
  rewrite Hl2nil in H2. rewrite app_nil_r in H2.
  subst l1.
  Right.
  entailer!.
  { unfold list_not_contains. auto. }
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process_default.
  Left.
  entailer!.
  { unfold list_contains. unfold list_not_contains in H4.
    rewrite H2.
    apply in_or_app. left. apply H4. }
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process_default.
  Exists nil.
  entailer!.
  { unfold unique_first_loop. split; [lia|].
    unfold seen_values. unfold seen_values_aux. auto. }
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process_default.
  Exists (output_l_2 ++ Znth i input_l 0 :: nil).
  entailer!.
  { lia. }
  { rewrite Zlength_app. simpl. rewrite H0. lia. }
  { lia. }
  { lia. }
  { unfold unique_first_loop.
    unfold unique_first_loop in H6.
    destruct H6 as [Hi Hseen].
    split; [lia|].
    unfold seen_values in *.
    unfold seen_values_aux in *.
    simpl.
    rewrite Znth_sublist by lia.
    destruct (in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux [] (sublist 0 i input_l))).
    - exfalso. apply n. rewrite Hseen. auto.
    - rewrite app_assoc. simpl. auto. }
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process_default.
  Exists output_l_2.
  entailer!.
  { lia. }
  { lia. }
  { lia. }
  { unfold unique_first_loop.
    unfold unique_first_loop in H6.
    destruct H6 as [Hi Hseen].
    split; [lia|]. auto. }
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process_default.
  Exists sorted_full_l output_l_2 output_size_2 data_2.
  entailer!.
  { lia. }
  { lia. }
  { unfold problem_34_spec.
    split; [|split].
    - unfold sorted_int_list_by in H3.
      simpl in H3.
      auto.
    - admit.
    - admit. }
Admitted.

Lemma proof_of_p034_unique_partial_solve_wit_6_pure : p034_unique_partial_solve_wit_6_pure.
Proof.
  pre_process_default.
  entailer!.
  { lia. }
  { rewrite H0. auto. }
Qed.

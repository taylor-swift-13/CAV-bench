Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260623_11433410842_p058_common Require Import p058_common_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

(* --------------------------------------------------------------- *)
(* Helper lemmas about common_values                              *)
(* --------------------------------------------------------------- *)

Lemma common_values_aux_app :
  forall l1 l2 seen lst,
    common_values_aux seen (l1 ++ l2) lst =
    common_values_aux (common_values_aux seen l1 lst) l2 lst.
Proof.
  induction l1 as [|h t IH]; simpl; intros; auto.
  destruct (in_dec Z.eq_dec h seen); auto.
  destruct (in_dec Z.eq_dec h lst); auto.
Qed.

Lemma common_values_aux_in_iff :
  forall rest seen l2 x,
    (forall y, In y seen -> In y l2) ->
    (In x (common_values_aux seen rest l2) <->
     In x seen \/ (In x rest /\ In x l2)).
Proof.
  induction rest as [|h t IH]; simpl; intros seen l2 x Hsub.
  { split; [tauto|]. intros [H|[Hin _]]; [auto|contradiction]. }
  destruct (in_dec Z.eq_dec h seen) as [Hh|Hh].
  { rewrite IH by auto. split.
    - intros [H|[Hin Hl]]; [tauto|]. right; split; [right; auto|auto].
    - intros [H|[[Hx|Hx] Hl]]; [tauto| |].
      + subst h. left; assumption.
      + right; split; auto. }
  destruct (in_dec Z.eq_dec h l2) as [Hhl|Hhl].
  { assert (Hsub' : forall y, In y (seen ++ (h :: nil)) -> In y l2).
    { intros y Hy. apply in_app_or in Hy.
      destruct Hy as [Hy|Hy]; [apply Hsub; auto|].
      simpl in Hy; destruct Hy as [Hy|Hy]; [subst; auto|contradiction]. }
    rewrite IH by auto.
    split.
    - intros [Hin|[Hin Hl]].
      + apply in_app_or in Hin.
        destruct Hin as [Hin|Hin]; [tauto|].
        simpl in Hin. destruct Hin as [Heq|Hin]; [|contradiction].
        subst x. right; split; [left; reflexivity|auto].
      + right; split; [right; auto|auto].
    - intros [Hin|[[Hx|Hx] Hl]].
      + left. apply in_or_app. left; auto.
      + subst h. left. apply in_or_app. right; simpl; auto.
      + right; split; auto. }
  rewrite IH by auto. split.
  - intros [H|[Hin Hl]]; [tauto|]. right; split; [right; auto|auto].
  - intros [H|[[Hx|Hx] Hl]]; [tauto| |].
    + subst h. exfalso; auto.
    + right; split; auto.
Qed.

Lemma common_values_aux_nodup :
  forall rest seen l2,
    NoDup seen ->
    NoDup (common_values_aux seen rest l2).
Proof.
  induction rest as [|h t IH]; simpl; intros; auto.
  destruct (in_dec Z.eq_dec h seen); auto.
  destruct (in_dec Z.eq_dec h l2); auto.
  apply IH. apply NoDup_app; auto.
  - constructor; [intros []|constructor].
  - intros x Hx Hin. simpl in Hin. destruct Hin as [Heq|Hf]; [subst x; contradiction|contradiction].
Qed.

Lemma common_values_in_iff :
  forall l1 l2 x,
    In x (common_values l1 l2) <-> (In x l1 /\ In x l2).
Proof.
  intros. unfold common_values.
  rewrite common_values_aux_in_iff by (intros ? []).
  split.
  - intros [H|H]; [contradiction|auto].
  - intros H. right; auto.
Qed.

Lemma common_values_nodup :
  forall l1 l2, NoDup (common_values l1 l2).
Proof.
  intros. unfold common_values. apply common_values_aux_nodup. constructor.
Qed.

(* --------------------------------------------------------------- *)
(* Helper lemma about sublist                                      *)
(* --------------------------------------------------------------- *)

Lemma sublist_split_one :
  forall (l : list Z) i,
    0 <= i < Zlength l ->
    sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (@sublist_single Z 0 i l) by lia.
  reflexivity.
Qed.

(* --------------------------------------------------------------- *)
(* Witness Proofs                                                 *)
(* --------------------------------------------------------------- *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) l.
  entailer!.
  - rewrite IntArray.seg_empty.
    entailer!.
  - unfold list_not_contains; simpl; intros [].
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  Exists pre_2 (tail suf_2).
  entailer!.
  - sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre pre_2 suf_2).
    + dump_pre_spatial; lia.
    + rewrite <- H1. cancel.
  - destruct suf_2 as [| h t].
    + rewrite app_nil_r in H1. rewrite H1 in H5. lia.
    + rewrite Z.sub_diag in H. unfold Znth in H. simpl in H. subst h.
      rewrite H1. reflexivity.
Qed.

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  assert (Hsuf_len: Zlength suf_2 = n_pre - i).
  { rewrite H1, Zlength_app in H5. lia. }
  destruct suf_2 as [|h t].
  { rewrite Zlength_nil in Hsuf_len. lia. }
  Exists (pre_2 ++ (h :: nil)) t.
  assert (Hh : Znth 0 (h :: t) 0 = h) by reflexivity.
  unfold Znth in H. rewrite Z.sub_diag in H. simpl in H.
  entailer!.
  - sep_apply_l_atomic (IntArray.seg_split_to_seg a_pre i (i+1) n_pre (h :: t)).
    { dump_pre_spatial; lia. }
    replace (i + 1 - i) with 1 by lia.
    replace (n_pre - i) with (Zlength (h :: t)) by lia.
    replace (sublist 0 1 (h :: t)) with (h :: nil).
    2:{ unfold sublist; simpl. reflexivity. }
    replace (sublist 1 (Zlength (h :: t)) (h :: t)) with t.
    2:{ pose proof (Zlength_nonneg t).
        rewrite sublist_cons2 by (rewrite Zlength_cons; lia).
        replace (1 - 1) with 0 by lia.
        rewrite Zlength_cons.
        replace (Z.succ (Zlength t) - 1) with (Zlength t) by lia.
        symmetry. apply sublist_self. reflexivity. }
    sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i (i+1) pre_2 (h :: nil)).
    { dump_pre_spatial; lia. }
    cancel.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply H6; auto.
    + simpl in Hin. destruct Hin as [Heq|]; [|contradiction].
      apply H. exact Heq.
  - rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
  - rewrite <- app_assoc. simpl. exact H1.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  - sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre pre suf).
    { dump_pre_spatial; lia. }
    rewrite <- H0. cancel.
  - assert (Hsuf : suf = nil).
    { destruct suf as [|h t]; auto.
      exfalso. rewrite H0, Zlength_app, Zlength_cons in H4.
      pose proof (Zlength_nonneg t). lia. }
    rewrite Hsuf in H0. rewrite app_nil_r in H0.
    rewrite H0. exact H5.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold list_contains. rewrite H. apply in_or_app. right; left; reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  Exists input_l1 (@nil Z).
  entailer!.
  - rewrite IntArray.seg_empty. entailer!.
    apply IntArray.undef_full_to_undef_seg.
  - unfold common_first_loop. split; [lia|].
    unfold common_values. simpl. reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (Znth i input_l1 0 :: nil) ++ sublist (output_size + 1) l1_size_pre full_l_2)
         (output_l_2 ++ (Znth i input_l1 0 :: nil)).
  assert (Hloop : common_first_loop input_l1 input_l2 (i + 1)
                    (output_l_2 ++ Znth i input_l1 0 :: nil)).
  { unfold common_first_loop in *.
    destruct H22 as [Hr Heq].
    split; [lia|].
    rewrite sublist_split_one by lia.
    unfold common_values.
    rewrite common_values_aux_app.
    simpl.
    fold (common_values (sublist 0 i input_l1) input_l2).
    rewrite <- Heq.
    destruct (in_dec Z.eq_dec (Znth i input_l1 0) output_l_2) as [Hin|Hnin].
    { exfalso. apply H4. unfold list_contains. exact Hin. }
    destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [|Hnotin].
    + reflexivity.
    + exfalso. apply Hnotin. exact H0. }
  assert (Hsub : sublist 0 (output_size + 1)
                   (output_l_2 ++ (Znth i input_l1 0 :: nil) ++
                    sublist (output_size + 1) l1_size_pre full_l_2)
                 = output_l_2 ++ Znth i input_l1 0 :: nil).
  { rewrite app_assoc.
    replace (output_size + 1) with
            (Zlength (output_l_2 ++ Znth i input_l1 0 :: nil)).
    2:{ rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
    rewrite sublist_app_exact1. reflexivity. }
  assert (Hlen : l1_size_pre =
                 Zlength (output_l_2 ++ (Znth i input_l1 0 :: nil) ++
                          sublist (output_size + 1) l1_size_pre full_l_2)).
  { rewrite Zlength_app, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_sublist by lia. lia. }
  assert (HlenOut : output_size + 1 = Zlength (output_l_2 ++ Znth i input_l1 0 :: nil)).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  entailer!.
Qed.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  pre_process.
  Exists full_l_2 output_l_2.
  entailer!.
  unfold common_first_loop in *.
  destruct H22 as [Hr Heq].
  split; [lia|].
  rewrite sublist_split_one by lia.
  unfold common_values.
  rewrite common_values_aux_app.
  simpl.
  fold (common_values (sublist 0 i input_l1) input_l2).
  rewrite <- Heq.
  destruct (in_dec Z.eq_dec (Znth i input_l1 0) output_l_2) as [Hin|Hnin].
  { exfalso. apply H4. unfold list_contains. exact Hin. }
  destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [Hin2|_].
  - exfalso. apply H0. unfold list_contains; exact Hin2.
  - reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  pre_process.
  Exists full_l_2 output_l_2.
  entailer!.
  unfold common_first_loop in *.
  destruct H19 as [Hr Heq].
  split; [lia|].
  rewrite sublist_split_one by lia.
  unfold common_values.
  rewrite common_values_aux_app.
  simpl.
  fold (common_values (sublist 0 i input_l1) input_l2).
  rewrite <- Heq.
  destruct (in_dec Z.eq_dec (Znth i input_l1 0) output_l_2) as [Hin|Hnin].
  - reflexivity.
  - exfalso. apply Hnin. unfold list_contains in H1. exact H1.
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  entailer!.
  unfold problem_58_spec.
  unfold common_first_loop in H20.
  destruct H20 as [Hr Heq].
  assert (Hil : i = l1_size_pre) by lia.
  subst i.
  rewrite (sublist_self input_l1 l1_size_pre H11) in Heq.
  unfold sorted_int_list_by in H2.
  simpl in H2.
  split; [|split].
  - intros x. split.
    + intros Hin.
      assert (HinO : In x output_l_2) by (apply (Permutation_in _ (Permutation_sym H3)); auto).
      rewrite Heq in HinO.
      apply common_values_in_iff in HinO. exact HinO.
    + intros [Hin1 Hin2].
      apply (Permutation_in _ H3).
      rewrite Heq. apply common_values_in_iff. split; auto.
  - exact H2.
  - apply Permutation_NoDup with (l := output_l_2); auto.
    rewrite Heq. apply common_values_nodup.
Qed.

Lemma proof_of_p058_common_which_implies_wit_1 : p058_common_which_implies_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p058_common_which_implies_wit_2 : p058_common_which_implies_wit_2.
Proof. pre_process. Qed.


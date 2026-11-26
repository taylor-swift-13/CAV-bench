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
From SimpleC.EE.CAV.verify_20260711_02422028664_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260711_02422028664_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

(* ===================================================================== *)
(* Helper lemmas (pure, algorithm-independent list/string facts)         *)
(* ===================================================================== *)

Lemma my_map_length : forall {A B} (f: A -> B) (l: list A),
  length (map f l) = length l.
Proof. intros A B f l. induction l; simpl; auto. Qed.

Lemma my_nth_error_nth : forall {A} (l: list A) (n: nat) (d x: A),
  nth_error l n = Some x -> nth n l d = x.
Proof.
  intros A l. induction l as [|a l IH]; intros [|n] d x H; simpl in *; try discriminate.
  - injection H as H; subst; reflexivity.
  - apply IH. exact H.
Qed.

Lemma my_nth_error_map_inv : forall {A B} (f: A -> B) (l: list A) (n: nat) (b: B),
  nth_error (map f l) n = Some b -> exists a, nth_error l n = Some a /\ b = f a.
Proof.
  intros A B f l. induction l as [|x l IH]; intros [|n] b H; simpl in *; try discriminate.
  - injection H as H. exists x. split; [reflexivity | congruence].
  - apply IH. exact H.
Qed.

Lemma zlength_zero_nil : forall {A} (l: list A), Zlength l = 0 -> l = nil.
Proof.
  intros A l H. rewrite Zlength_correct in H.
  destruct l; simpl in *; [reflexivity | lia].
Qed.

Lemma nth_error_map_Znth : forall (f: list Z -> string) (rows: list (list Z)) (idx: Z),
  0 <= idx < Zlength rows ->
  nth_error (map f rows) (Z.to_nat idx) = Some (f (Znth idx rows nil)).
Proof.
  intros f rows idx H.
  assert (Hlt: (Z.to_nat idx < length rows)%nat) by (rewrite Zlength_correct in H; lia).
  unfold Znth.
  set (n := Z.to_nat idx) in *. clearbody n. clear H idx.
  revert n Hlt. induction rows as [|r rs IH]; intros [|n] Hlt; simpl in *; try lia.
  - reflexivity.
  - apply IH. lia.
Qed.

(* ===================================================================== *)
(* Helper lemmas about the case's spec definitions                       *)
(* ===================================================================== *)

Lemma string_of_list_z_12_length : forall l,
  String.length (string_of_list_z_12 l) = length l.
Proof. induction l; simpl; auto. Qed.

Lemma row_string_length_eq : forall row,
  Z.of_nat (String.length (row_string_z_12 row)) = row_len_z_12 row.
Proof.
  intros. unfold row_string_z_12, row_len_z_12, string_length.
  rewrite string_of_list_z_12_length. rewrite Zlength_correct. reflexivity.
Qed.

Lemma row_string_length_le : forall a b,
  row_len_z_12 a <= row_len_z_12 b ->
  (String.length (row_string_z_12 a) <= String.length (row_string_z_12 b))%nat.
Proof.
  intros a b H. pose proof (row_string_length_eq a). pose proof (row_string_length_eq b). lia.
Qed.

Lemma row_string_length_lt : forall a b,
  row_len_z_12 a < row_len_z_12 b ->
  (String.length (row_string_z_12 a) < String.length (row_string_z_12 b))%nat.
Proof.
  intros a b H. pose proof (row_string_length_eq a). pose proof (row_string_length_eq b). lia.
Qed.

Lemma zlength_c_string : forall s, Zlength (c_string s) = string_length s + 1.
Proof. intros. unfold c_string, string_length. rewrite Zlength_app_cons. reflexivity. Qed.

Lemma rows_well_formed_Zlength : forall rows n,
  rows_well_formed_12 rows n -> Zlength rows = n.
Proof. intros rows n H. unfold rows_well_formed_12 in H. destruct H as [H _]. exact H. Qed.

Lemma rows_well_formed_elem : forall rows n k,
  rows_well_formed_12 rows n -> 0 <= k < n ->
  Znth k rows nil = c_string (row_payload_z_12 (Znth k rows nil)) /\
  valid_string (row_payload_z_12 (Znth k rows nil)) /\
  string_length (row_payload_z_12 (Znth k rows nil)) < INT_MAX.
Proof.
  intros rows n k Hwf Hk. unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [_ Hall]. specialize (Hall k Hk). cbv zeta in Hall. exact Hall.
Qed.

(* ===================================================================== *)
(* Helper lemmas about longest_prefix_z_12                               *)
(* ===================================================================== *)

Lemma longest_prefix_init : forall rows, longest_prefix_z_12 rows 0 (-1) (-1).
Proof.
  intros. unfold longest_prefix_z_12. split.
  - split; [lia | apply Zlength_nonneg].
  - left. repeat split; reflexivity.
Qed.

Lemma longest_prefix_pos_facts : forall rows k best_idx best,
  0 < k ->
  longest_prefix_z_12 rows k best_idx best ->
  0 <= best_idx < k /\
  best = row_len_z_12 (Znth best_idx rows nil) /\
  (forall j, 0 <= j < k -> row_len_z_12 (Znth j rows nil) <= best) /\
  (forall j, 0 <= j < best_idx -> row_len_z_12 (Znth j rows nil) < best).
Proof.
  intros rows k best_idx best Hk Hlp.
  unfold longest_prefix_z_12 in Hlp.
  destruct Hlp as [_ [[Hk0 _] | H]].
  - lia.
  - destruct H as [_ [Hbi [Hbl [Hle Hlt]]]]. auto.
Qed.

Lemma longest_prefix_step_gt : forall rows i best_idx best retval,
  0 <= i < Zlength rows ->
  longest_prefix_z_12 rows i best_idx best ->
  retval = row_len_z_12 (Znth i rows nil) ->
  retval > best ->
  longest_prefix_z_12 rows (i + 1) i retval.
Proof.
  intros rows i best_idx best retval Hi Hlp Hret Hgt.
  unfold longest_prefix_z_12 in *.
  destruct Hlp as [Hk [ [Hk0 [Hbi Hbl]] | [Hk0 [Hbi [Hbl [Hle Hlt]]]] ]].
  - subst i best_idx best.
    split; [lia|]. right.
    split; [lia|]. split; [lia|]. split; [exact Hret|].
    split.
    + intros j Hj. assert (j = 0) by lia. subst j. rewrite <- Hret. lia.
    + intros j Hj. lia.
  - split; [lia|]. right.
    split; [lia|]. split; [lia|]. split; [exact Hret|].
    split.
    + intros j Hj.
      destruct (Z.eq_dec j i).
      * subst j. rewrite <- Hret. lia.
      * specialize (Hle j ltac:(lia)). lia.
    + intros j Hj. specialize (Hle j ltac:(lia)). lia.
Qed.

Lemma longest_prefix_step_le : forall rows i best_idx best retval,
  0 <= i < Zlength rows ->
  longest_prefix_z_12 rows i best_idx best ->
  retval = row_len_z_12 (Znth i rows nil) ->
  retval <= best ->
  longest_prefix_z_12 rows (i + 1) best_idx best.
Proof.
  intros rows i best_idx best retval Hi Hlp Hret Hle2.
  unfold longest_prefix_z_12 in *.
  destruct Hlp as [Hk [ [Hk0 [Hbi Hbl]] | [Hk0 [Hbi [Hbl [Hle Hlt]]]] ]].
  - subst best. exfalso.
    assert (0 <= retval).
    { rewrite Hret. unfold row_len_z_12, string_length. apply Zlength_nonneg. }
    lia.
  - split; [lia|]. right.
    split; [lia|]. split; [lia|]. split; [exact Hbl|].
    split.
    + intros j Hj.
      destruct (Z.eq_dec j i).
      * subst j. rewrite <- Hret. lia.
      * apply Hle. lia.
    + intros j Hj. apply Hlt. lia.
Qed.

(* problem_12_spec_some_z from the exit invariant *)
Lemma spec_some_from_longest_prefix : forall rows best_idx best,
  0 < Zlength rows ->
  0 <= best_idx < Zlength rows ->
  best = row_len_z_12 (Znth best_idx rows nil) ->
  (forall j, 0 <= j < Zlength rows -> row_len_z_12 (Znth j rows nil) <= best) ->
  (forall j, 0 <= j < best_idx -> row_len_z_12 (Znth j rows nil) < best) ->
  problem_12_spec_some_z rows best_idx.
Proof.
  intros rows best_idx best Hpos Hidx Hbest Hle Hlt.
  unfold problem_12_spec_some_z, problem_12_spec, rows_to_strings_z_12.
  right.
  exists (row_string_z_12 (Znth best_idx rows nil)), (Z.to_nat best_idx).
  split; [reflexivity | ].
  split.
  { rewrite my_map_length. rewrite Zlength_correct in Hpos. lia. }
  split.
  { rewrite my_map_length. rewrite Zlength_correct in Hidx. lia. }
  split.
  { apply nth_error_map_Znth. exact Hidx. }
  split.
  - intros j Hj.
    destruct (nth_error (map row_string_z_12 rows) j) as [s0|] eqn:E.
    + exists s0. intros _.
      apply my_nth_error_map_inv in E. destruct E as [r0 [Hr0 ->]].
      apply row_string_length_le.
      rewrite <- Hbest.
      assert (Hzz: Znth (Z.of_nat j) rows nil = r0).
      { unfold Znth. rewrite Nat2Z.id. apply (my_nth_error_nth rows j nil r0 Hr0). }
      rewrite <- Hzz. apply Hle.
      rewrite my_map_length in Hj. rewrite Zlength_correct. lia.
    + exists EmptyString. intros Himp. discriminate.
  - intros j Hj.
    destruct (nth_error (map row_string_z_12 rows) j) as [s0|] eqn:E.
    + exists s0. intros _.
      apply my_nth_error_map_inv in E. destruct E as [r0 [Hr0 ->]].
      apply row_string_length_lt.
      rewrite <- Hbest.
      assert (Hzz: Znth (Z.of_nat j) rows nil = r0).
      { unfold Znth. rewrite Nat2Z.id. apply (my_nth_error_nth rows j nil r0 Hr0). }
      rewrite <- Hzz. apply Hlt.
      split; [lia | ].
      assert (Hbid: 0 <= best_idx) by lia. lia.
    + exists EmptyString. intros Himp. discriminate.
Qed.

(* ===================================================================== *)
(* Witness proofs                                                        *)
(* ===================================================================== *)

Lemma proof_of_longest_entail_wit_1_split_goal_1 : longest_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  pre_process_default.
  entailer!.
  apply longest_prefix_init.
Qed.

Lemma proof_of_longest_entail_wit_2_1_split_goal_1 : longest_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_2_1 : longest_entail_wit_2_1.
Proof.
  pre_process_default.
  assert (Hnew : longest_prefix_z_12 rows (i + 1) i retval).
  { eapply longest_prefix_step_gt.
    - match goal with H : rows_well_formed_12 rows ?n |- _ =>
        rewrite (rows_well_formed_Zlength rows n H) end. lia.
    - eassumption.
    - unfold row_len_z_12; eassumption.
    - eassumption. }
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_2_2_split_goal_1 : longest_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_entail_wit_2_2 : longest_entail_wit_2_2.
Proof.
  pre_process_default.
  assert (Hnew : longest_prefix_z_12 rows (i + 1) best_idx best).
  { eapply longest_prefix_step_le.
    - match goal with H : rows_well_formed_12 rows ?n |- _ =>
        rewrite (rows_well_formed_Zlength rows n H) end. lia.
    - eassumption.
    - unfold row_len_z_12; eassumption.
    - eassumption. }
  entailer!.
Qed.

Lemma proof_of_longest_return_wit_1 : longest_return_wit_1.
Proof.
  pre_process_default.
  assert (Hspec : problem_12_spec_some_z rows best_idx_2).
  { destruct (longest_prefix_pos_facts rows strings_size_pre best_idx_2 best
      ltac:(lia) ltac:(eassumption)) as [Hbi [Hbl [Hle Hlt]]].
    match goal with H : rows_well_formed_12 rows ?n |- _ =>
      pose proof (rows_well_formed_Zlength rows n H) as Hzl end.
    apply (spec_some_from_longest_prefix rows best_idx_2 best).
    - rewrite Hzl. lia.
    - rewrite Hzl. lia.
    - exact Hbl.
    - rewrite Hzl. exact Hle.
    - exact Hlt. }
  Right.
  Exists row_ptr best_idx_2.
  entailer!.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  pre_process_default.
  match goal with H : rows_well_formed_12 rows ?n |- _ =>
    pose proof (rows_well_formed_Zlength rows n H) as Hzl end.
  assert (Hnil : rows = nil).
  { apply zlength_zero_nil. rewrite Hzl. lia. }
  assert (Hspec : problem_12_spec_none_z rows).
  { unfold problem_12_spec_none_z, problem_12_spec, rows_to_strings_z_12.
    left. rewrite Hnil. simpl. split; reflexivity. }
  Left.
  entailer!.
Qed.

Lemma proof_of_longest_partial_solve_wit_5_pure_split_goal_1 : longest_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_partial_solve_wit_5_pure : longest_partial_solve_wit_5_pure.
Proof.
  pre_process_default.
  entailer!.
  match goal with H : longest_prefix_z_12 rows i best_idx best |- _ =>
    replace strings_size_pre with i by lia; exact H end.
Qed.

Lemma proof_of_longest_which_implies_wit_1_split_goal_1 : longest_which_implies_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_longest_which_implies_wit_1_split_goal_2 : longest_which_implies_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_longest_which_implies_wit_1_split_goal_spatial : longest_which_implies_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_longest_which_implies_wit_1 : longest_which_implies_wit_1.
Proof.
  pre_process_default.
  destruct (rows_well_formed_elem rows strings_size_pre i
    ltac:(assumption) ltac:(lia)) as [Hrow [Hvalid Hslen]].
  sep_apply (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows ltac:(lia)).
  Intros row_ptr.
  Exists row_ptr.
  unfold StorePtrAsElement.storeA.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  unfold store_string.
  rewrite <- (zlength_c_string (row_payload_z_12 (Znth i rows nil))).
  rewrite <- Hrow.
  entailer!.
Qed.

Lemma proof_of_longest_which_implies_wit_2_split_goal_spatial : longest_which_implies_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_longest_which_implies_wit_2 : longest_which_implies_wit_2.
Proof.
  pre_process_default.
  destruct (rows_well_formed_elem rows strings_size_pre i
    ltac:(assumption) ltac:(lia)) as [Hrow [Hvalid Hslen]].
  unfold store_string.
  rewrite <- (zlength_c_string (row_payload_z_12 (Znth i rows nil))).
  rewrite <- Hrow.
  pose proof (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows
    (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_longest_which_implies_wit_3 : longest_which_implies_wit_3.
Proof.
  pre_process_default.
  destruct (longest_prefix_pos_facts rows strings_size_pre best_idx best
    ltac:(lia) ltac:(eassumption)) as [Hbi [Hbl [Hle Hlt]]].
  sep_apply (CharPtrArray2.full_split_to_missing_i strings_pre best_idx strings_size_pre rows ltac:(lia)).
  Intros row_ptr.
  Exists row_ptr.
  unfold StorePtrAsElement.storeA.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth best_idx rows nil)) (Znth best_idx rows nil))
    with (CharArray.full row_ptr (Zlength (Znth best_idx rows nil)) (Znth best_idx rows nil)).
  entailer!.
Qed.

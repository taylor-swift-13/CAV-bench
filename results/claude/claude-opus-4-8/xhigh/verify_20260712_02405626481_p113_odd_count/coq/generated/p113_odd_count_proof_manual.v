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
From SimpleC.EE.CAV.verify_20260712_02405626481_p113_odd_count Require Import p113_odd_count_goal.
From SimpleC.EE.CAV.verify_20260712_02405626481_p113_odd_count Require Import p113_odd_count_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p113_odd_count.
Local Open Scope sac.

(* ===================== helper lemmas ===================== *)
Lemma firstn_snoc_nth : forall (A:Type) (n:nat) (l:list A) (d:A),
  (n < List.length l)%nat -> List.firstn (S n) l = (List.firstn n l ++ (List.nth n l d :: nil))%list.
Proof.
  induction n; intros l d Hn; destruct l as [|x l']; simpl in *; try lia.
  - reflexivity.
  - rewrite (IHn l' d) by lia. reflexivity.
Qed.

Lemma count_odd_snoc : forall l a,
  count_odd_digits_payload_113 (l ++ (a::nil)) =
  count_odd_digits_payload_113 l + (if is_odd_digit_z_113 a then 1 else 0).
Proof. induction l; intros; simpl; [lia| rewrite IHl; lia]. Qed.

Lemma count_odd_nonneg : forall l, 0 <= count_odd_digits_payload_113 l.
Proof. induction l; simpl; [lia| destruct (is_odd_digit_z_113 a); lia]. Qed.

Lemma count_odd_le : forall l, count_odd_digits_payload_113 l <= Zlength l.
Proof. induction l; simpl; [rewrite Zlength_nil; lia| rewrite Zlength_cons; destruct (is_odd_digit_z_113 a); lia]. Qed.

Lemma sublist_0_self : forall (A:Type) (l : list A), sublist 0 (Zlength l) l = l.
Proof.
  intros. unfold sublist. simpl. rewrite Zlength_correct, Nat2Z.id. apply List.firstn_all.
Qed.

Lemma sublist_0_snoc : forall (A:Type) (l : list A) (j : Z) (d : A),
  0 <= j < Zlength l ->
  sublist 0 (j + 1) l = (sublist 0 j l ++ (Znth j l d :: nil))%list.
Proof.
  intros A l j d [Hj Hj2]. unfold sublist, Znth. simpl.
  rewrite Zlength_correct in Hj2.
  replace (Z.to_nat (j+1)) with (S (Z.to_nat j)) by lia.
  apply firstn_snoc_nth. lia.
Qed.

Lemma prefix_step : forall s j,
  0 <= j < Zlength s ->
  odd_digit_count_prefix_113 s (j+1) =
  odd_digit_count_prefix_113 s j + (if is_odd_digit_z_113 (Znth j s 0) then 1 else 0).
Proof.
  intros. unfold odd_digit_count_prefix_113.
  rewrite (sublist_0_snoc _ s j 0) by lia.
  rewrite count_odd_snoc. reflexivity.
Qed.

Lemma prefix_full : forall s,
  odd_digit_count_prefix_113 s (Zlength s) = count_odd_digits_payload_113 s.
Proof. intros. unfold odd_digit_count_prefix_113. rewrite sublist_0_self. reflexivity. Qed.

Lemma uint_digits_ascii : forall d, Forall (fun c => 48 <= c <= 57) (uint_digits_z_113 d).
Proof. induction d; simpl; repeat constructor; try lia; auto. Qed.

Lemma decimal_ascii : forall n, Forall (fun c => 48 <= c <= 57) (decimal_digits_113 n).
Proof.
  intros. unfold decimal_digits_113.
  destruct (N.to_uint (N.of_nat (Z.to_nat n))); try apply uint_digits_ascii.
  repeat constructor; lia.
Qed.

Lemma Zlength_cons_pos : forall (A:Type) (x:A) l, 1 <= Zlength (x::l).
Proof. intros. rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia. Qed.

Lemma decimal_nonempty : forall n, 1 <= Zlength (decimal_digits_113 n).
Proof.
  intros. unfold decimal_digits_113.
  destruct (N.to_uint (N.of_nat (Z.to_nat n))); simpl; apply Zlength_cons_pos.
Qed.

Lemma replace_i_app : forall t1 t2 digits,
  replace_i_payload_113 (t1 ++ t2) digits =
  (replace_i_payload_113 t1 digits ++ replace_i_payload_113 t2 digits)%list.
Proof.
  induction t1; intros; simpl; [reflexivity|].
  destruct (Z.eqb a 105); rewrite IHt1; rewrite <- ?app_assoc; reflexivity.
Qed.

Lemma count_i_app : forall t1 t2,
  count_i_payload_113 (t1 ++ t2) = count_i_payload_113 t1 + count_i_payload_113 t2.
Proof. induction t1; intros; simpl; [lia| rewrite IHt1; lia]. Qed.

Lemma replace_i_len : forall tmpl digits,
  Zlength (replace_i_payload_113 tmpl digits) =
  Zlength tmpl - count_i_payload_113 tmpl + count_i_payload_113 tmpl * Zlength digits.
Proof.
  induction tmpl as [|a tmpl IH]; intros digits.
  - cbn [replace_i_payload_113 count_i_payload_113]. rewrite !Zlength_nil. nia.
  - cbn [replace_i_payload_113 count_i_payload_113]. rewrite Zlength_cons.
    destruct (Z.eqb a 105) eqn:E.
    + rewrite Zlength_app, IH. nia.
    + rewrite Zlength_cons, IH. nia.
Qed.

Lemma replace_i_single : forall a digits,
  replace_i_payload_113 (a :: nil) digits = if Z.eqb a 105 then digits else (a :: nil).
Proof. intros. simpl. destruct (Z.eqb a 105); [rewrite app_nil_r|]; reflexivity. Qed.

Lemma template_prefix_0 : forall digits, template_prefix_payload_113 0 digits = nil.
Proof. intros. reflexivity. Qed.

Lemma template_prefix_step : forall t digits,
  0 <= t < 56 ->
  template_prefix_payload_113 (t + 1) digits =
  (template_prefix_payload_113 t digits ++
    (if Z.eqb (Znth t template_payload_113 0) 105 then digits else (Znth t template_payload_113 0 :: nil)))%list.
Proof.
  intros t digits Ht. unfold template_prefix_payload_113.
  assert (Hlen: List.length template_payload_113 = 56%nat) by (vm_compute; reflexivity).
  replace (Z.to_nat (t + 1)) with (S (Z.to_nat t)) by lia.
  rewrite (firstn_snoc_nth _ (Z.to_nat t) template_payload_113 0) by (rewrite Hlen; lia).
  rewrite replace_i_app. rewrite replace_i_single. unfold Znth. reflexivity.
Qed.

Lemma replace_i_template_len : forall digits,
  Zlength (replace_i_payload_113 template_payload_113 digits) = 52 + 4 * Zlength digits.
Proof. intros. rewrite replace_i_len.
  replace (Zlength template_payload_113) with 56 by (vm_compute; reflexivity).
  replace (count_i_payload_113 template_payload_113) with 4 by (vm_compute; reflexivity).
  lia.
Qed.

Lemma template_prefix_full : forall digits, template_prefix_payload_113 56 digits = replace_i_payload_113 template_payload_113 digits.
Proof. intros. unfold template_prefix_payload_113. replace (Z.to_nat 56) with 56%nat by lia.
  rewrite List.firstn_all2 by (vm_compute; lia). reflexivity. Qed.

Lemma template_prefix_len_le : forall t digits, 0 <= t ->
  Zlength (template_prefix_payload_113 t digits) <= Zlength (replace_i_payload_113 template_payload_113 digits).
Proof.
  intros t digits Ht. unfold template_prefix_payload_113.
  rewrite <- (List.firstn_skipn (Z.to_nat t) template_payload_113) at 2.
  rewrite replace_i_app. rewrite Zlength_app.
  pose proof (Zlength_nonneg (replace_i_payload_113 (List.skipn (Z.to_nat t) template_payload_113) digits)). lia.
Qed.

Lemma template_stringtolist : StringToList template_literal_113 (StringLength template_literal_113 + 1) = (template_payload_113 ++ (0 :: nil))%list.
Proof. vm_compute. reflexivity. Qed.

Lemma tpl_read : forall t, 0 <= t < 56 ->
  Znth t (StringToList template_literal_113 (StringLength template_literal_113 + 1)) 0 = Znth t template_payload_113 0.
Proof. intros t Ht. rewrite template_stringtolist. unfold Znth.
  rewrite app_nth1. reflexivity.
  assert (Hlen: List.length template_payload_113 = 56%nat) by (vm_compute; reflexivity).
  rewrite Hlen; lia.
Qed.

Lemma odd_count_rows_firstn_step : forall rows i,
  0 <= i < Zlength rows ->
  odd_count_rows_113 (List.firstn (Z.to_nat (i+1)) rows) =
  (odd_count_rows_113 (List.firstn (Z.to_nat i) rows) ++ (odd_count_row_113 (Znth i rows nil_z_113) :: nil))%list.
Proof.
  intros rows i Hi. unfold odd_count_rows_113.
  replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
  rewrite (firstn_snoc_nth _ (Z.to_nat i) rows nil_z_113) by (rewrite Zlength_correct in Hi; lia).
  rewrite map_app. simpl. unfold Znth. reflexivity.
Qed.

Local Open Scope sac.

Lemma heap_snoc_fold : forall ps rs p r,
  Zlength ps = Zlength rs ->
  odd_count_rows_heap_113 ps rs ** CharArray.full p (Zlength r) r |--
  odd_count_rows_heap_113 (ps ++ (p::nil)) (rs ++ (r::nil)).
Proof.
  induction ps as [|a ps IH]; intros rs p r Hlen; destruct rs as [|z rs].
  - simpl. entailer!.
  - rewrite Zlength_nil, Zlength_cons in Hlen. pose proof (Zlength_nonneg rs). lia.
  - rewrite Zlength_nil, Zlength_cons in Hlen. pose proof (Zlength_nonneg ps). lia.
  - simpl. rewrite Zlength_cons, Zlength_cons in Hlen.
    assert (Hl: Zlength ps = Zlength rs) by lia.
    sep_apply (IH rs p r Hl). entailer!.
Qed.

(* ===================== witness proofs ===================== *)

Lemma proof_of_odd_count_safety_wit_25_split_goal_1 : odd_count_safety_wit_25_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_25_split_goal_2 : odd_count_safety_wit_25_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_25 : odd_count_safety_wit_25.
Proof. Admitted. 

Lemma proof_of_odd_count_safety_wit_26_split_goal_1 : odd_count_safety_wit_26_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_26_split_goal_2 : odd_count_safety_wit_26_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_26 : odd_count_safety_wit_26.
Proof. Admitted. 

Lemma proof_of_odd_count_safety_wit_27_split_goal_1 : odd_count_safety_wit_27_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_27_split_goal_2 : odd_count_safety_wit_27_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_27 : odd_count_safety_wit_27.
Proof. Admitted. 

Lemma proof_of_odd_count_safety_wit_31_split_goal_1 : odd_count_safety_wit_31_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_31_split_goal_2 : odd_count_safety_wit_31_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_safety_wit_31 : odd_count_safety_wit_31.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_1 : odd_count_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_2 : odd_count_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_3_1 : odd_count_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_3_2 : odd_count_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_3_3 : odd_count_entail_wit_3_3.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_3_4 : odd_count_entail_wit_3_4.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_4 : odd_count_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_5 : odd_count_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_6_1 : odd_count_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_6_2 : odd_count_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_odd_count_return_wit_1 : odd_count_return_wit_1.
Proof. Admitted. 

Lemma proof_of_odd_count_partial_solve_wit_4_pure_split_goal_1 : odd_count_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_4_pure_split_goal_2 : odd_count_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_4_pure : odd_count_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_odd_count_partial_solve_wit_6_pure_split_goal_1 : odd_count_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_6_pure_split_goal_2 : odd_count_partial_solve_wit_6_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_6_pure : odd_count_partial_solve_wit_6_pure.
Proof. Admitted. 

Lemma proof_of_odd_count_partial_solve_wit_7_pure_split_goal_1 : odd_count_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_7_pure_split_goal_2 : odd_count_partial_solve_wit_7_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_7_pure : odd_count_partial_solve_wit_7_pure.
Proof. Admitted. 

Lemma proof_of_odd_count_partial_solve_wit_8_pure_split_goal_1 : odd_count_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_8_pure : odd_count_partial_solve_wit_8_pure.
Proof. Admitted. 

Lemma proof_of_odd_count_partial_solve_wit_10_pure_split_goal_1 : odd_count_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_10_pure_split_goal_2 : odd_count_partial_solve_wit_10_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_odd_count_partial_solve_wit_10_pure : odd_count_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_odd_count_which_implies_wit_1_split_goal_spatial : odd_count_which_implies_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_odd_count_which_implies_wit_1 : odd_count_which_implies_wit_1.
Proof. Admitted. 

Lemma proof_of_odd_count_which_implies_wit_2_split_goal_spatial : odd_count_which_implies_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_odd_count_which_implies_wit_2 : odd_count_which_implies_wit_2.
Proof. Admitted. 


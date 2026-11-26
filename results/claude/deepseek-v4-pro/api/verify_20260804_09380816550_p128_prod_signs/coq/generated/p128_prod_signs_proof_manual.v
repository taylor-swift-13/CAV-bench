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
From SimpleC.EE.CAV.verify_20260804_09380816550_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

(* ========== Helper Lemmas ========== *)

(* sum_abs_prefix (Zlength l) l = fold_right Z.add 0 (map Z.abs l) *)
Lemma sum_abs_prefix_Zlength : forall (l : list Z),
  sum_abs_prefix (Zlength l) l = fold_right Z.add 0 (map Z.abs l).
Proof.
  intros l.
  unfold sum_abs_prefix, sublist.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  simpl.
  rewrite firstn_all. reflexivity.
Qed.

(* prod_sgn_prefix (Zlength l) l = fold_right Z.mul 1 (map Z.sgn l) *)
Lemma prod_sgn_prefix_Zlength : forall (l : list Z),
  prod_sgn_prefix (Zlength l) l = fold_right Z.mul 1 (map Z.sgn l).
Proof.
  intros l.
  unfold prod_sgn_prefix, sublist.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  simpl.
  rewrite firstn_all. reflexivity.
Qed.

(* prod_sgn_prefix is always in {-1, 0, 1} *)
Lemma fold_right_sgn_range : forall (l : list Z),
  fold_right Z.mul 1 (map Z.sgn l) = -1 \/ fold_right Z.mul 1 (map Z.sgn l) = 0 \/ fold_right Z.mul 1 (map Z.sgn l) = 1.
Proof.
  induction l as [|x xs IH].
  - right; right; reflexivity.
  - simpl.
    destruct (Z.eq_dec x 0) as [Hx0|Hx0].
    + subst x. rewrite Z.sgn_0.
      destruct IH as [H| [H|H]]; rewrite H; simpl; auto.
    + destruct (Z_lt_le_dec x 0) as [Hxlt|Hxge].
      * rewrite Z.sgn_neg by lia.
        destruct IH as [H| [H|H]]; rewrite H; simpl; auto.
      * rewrite Z.sgn_pos by lia.
        destruct IH as [H| [H|H]]; rewrite H; simpl; auto.
Qed.

Lemma prod_sgn_prefix_range : forall (l : list Z) (i : Z),
  prod_sgn_prefix i l = -1 \/ prod_sgn_prefix i l = 0 \/ prod_sgn_prefix i l = 1.
Proof.
  intros l i.
  unfold prod_sgn_prefix, sublist.
  simpl.
  apply fold_right_sgn_range.
Qed.

(* firstn property: firstn (Z.to_nat i + 1) l = firstn (Z.to_nat i) l ++ [Znth i l 0] *)
Lemma firstn_succ_Znth : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  firstn (Z.to_nat i + 1) l = firstn (Z.to_nat i) l ++ (Znth i l 0) :: nil.
Proof.
  induction l as [|x xs IH]; intros i Hi.
  - rewrite Zlength_correct in Hi. simpl in Hi. lia.
  - destruct (Z.eq_dec i 0).
    + subst i. simpl. reflexivity.
    + assert (Hi' : 0 <= i - 1 < Zlength xs).
      { rewrite Zlength_cons in Hi. simpl in Hi. lia. }
      specialize (IH (i - 1) Hi').
      assert (Hpos: Z.to_nat i = S (Z.to_nat (i - 1))).
      { rewrite <- Z2Nat.inj_succ by lia.
        rewrite Z.add_sub_assoc, Z.sub_add by lia.
        reflexivity. }
      rewrite Hpos.
      simpl.
      rewrite IH.
      rewrite Znth_cons by lia.
      simpl.
      reflexivity.
Qed.

(* sum_abs_prefix (i+1) l = sum_abs_prefix i l + Z.abs (Znth i l 0) *)
Lemma sum_abs_prefix_succ : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  sum_abs_prefix (i + 1) l = sum_abs_prefix i l + Z.abs (Znth i l 0).
Proof.
  intros l i Hi.
  unfold sum_abs_prefix, sublist.
  rewrite !Z2Nat.inj_add by lia.
  simpl.
  rewrite firstn_succ_Znth by assumption.
  rewrite map_app.
  rewrite fold_right_app.
  simpl. lia.
Qed.

(* prod_sgn_prefix (i+1) l = prod_sgn_prefix i l * Z.sgn (Znth i l 0) *)
Lemma prod_sgn_prefix_succ : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  prod_sgn_prefix (i + 1) l = prod_sgn_prefix i l * Z.sgn (Znth i l 0).
Proof.
  intros l i Hi.
  unfold prod_sgn_prefix, sublist.
  rewrite !Z2Nat.inj_add by lia.
  simpl.
  rewrite firstn_succ_Znth by assumption.
  rewrite map_app.
  rewrite fold_right_app.
  simpl. lia.
Qed.

(* ========== Manual Proof Obligations ========== *)

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process; split_pures; dump_pre_spatial; try apply Z.abs_eq; try lia; try reflexivity.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process; split_pures; dump_pre_spatial; try apply Z.abs_neq; try lia; try reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | H: prod_signs_int_range ?l |- _ =>
      unfold prod_signs_int_range in H; destruct H as [Hrange Hsum]
  end.
  match goal with
  | H: prod_signs_prefix ?i ?l ?s ?p |- _ =>
      unfold prod_signs_prefix in H; destruct H as [[Hilo Hihi] [Hsum_eq Hprods_eq]]
  end.
  rewrite Hsum_eq in *.
  assert (Hi1: 0 <= i < Zlength input_l).
  { rewrite <- H1. lia. }
  eapply Hsum with (i := i + 1) in Hihi.
  - destruct Hihi as [Hsum_lo Hsum_hi].
    split_pures.
    + dump_pre_spatial.
      rewrite sum_abs_prefix_succ by assumption.
      exact Hsum_hi.
    + dump_pre_spatial. lia.
  - lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  pre_process.
  match goal with
  | H: prod_signs_prefix ?i ?l ?s ?p |- _ =>
      unfold prod_signs_prefix in H; destruct H as [[Hilo Hihi] [Hsum_eq Hprods_eq]]
  end.
  rewrite Hprods_eq in *.
  split_pures.
  dump_pre_spatial.
  destruct (prod_sgn_prefix_range input_l i) as [Hv| [Hv|Hv]]; rewrite Hv.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  pre_process.
  match goal with
  | H: prod_signs_int_range ?l |- _ =>
      unfold prod_signs_int_range in H; destruct H as [Hrange Hsum]
  end.
  match goal with
  | H: prod_signs_prefix ?i ?l ?s ?p |- _ =>
      unfold prod_signs_prefix in H; destruct H as [[Hilo Hihi] [Hsum_eq Hprods_eq]]
  end.
  rewrite Hsum_eq in *.
  rewrite Hprods_eq in *.
  assert (Hi_eq: i = Zlength input_l).
  { rewrite H0 in H. lia. }
  rewrite Hi_eq in *.
  apply Hsum in Hihi.
  destruct Hihi as [Hsum_lo Hsum_hi].
  split_pures.
  - dump_pre_spatial.
    destruct (prod_sgn_prefix_range input_l (Zlength input_l)) as [Hv| [Hv|Hv]]; rewrite Hv.
    + assert (INT_MIN <= - sum_abs_prefix (Zlength input_l) input_l) by lia.
      lia.
    + lia.
    + exact Hsum_hi.
  - dump_pre_spatial.
    destruct (prod_sgn_prefix_range input_l (Zlength input_l)) as [Hv| [Hv|Hv]]; rewrite Hv.
    + assert (- sum_abs_prefix (Zlength input_l) input_l <= INT_MAX) by lia.
      lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold prod_signs_prefix. split; [|split].
      * lia.
      * unfold sum_abs_prefix. simpl. reflexivity.
      * unfold prod_sgn_prefix. simpl. reflexivity.
  - dump_pre_spatial. cancel.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prod_signs_prefix. split; [|split].
      * lia.
      * rewrite sum_abs_prefix_succ.
        -- rewrite H. rewrite H2. reflexivity.
        -- rewrite H0. lia.
      * rewrite prod_sgn_prefix_succ.
        -- rewrite H3.
           assert (Z.sgn (Znth i input_l 0) = -1).
           { apply Z.sgn_neg; lia. }
           rewrite H4. lia.
        -- rewrite H0. lia.
  - dump_pre_spatial. cancel.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prod_signs_prefix. split; [|split].
      * lia.
      * rewrite sum_abs_prefix_succ.
        -- rewrite H. rewrite H2. reflexivity.
        -- rewrite H0. lia.
      * rewrite prod_sgn_prefix_succ.
        -- rewrite H3.
           assert (Znth i input_l 0 > 0).
           { lia. }
           rewrite Z.sgn_pos by lia.
           rewrite Z.mul_1_r. reflexivity.
        -- rewrite H0. lia.
  - dump_pre_spatial. cancel.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prod_signs_prefix. split; [|split].
      * lia.
      * rewrite sum_abs_prefix_succ.
        -- rewrite H. rewrite H2. rewrite H. rewrite Z.abs_0. lia.
        -- rewrite H0. lia.
      * rewrite prod_sgn_prefix_succ.
        -- rewrite H3. rewrite H. rewrite Z.sgn_0. lia.
        -- rewrite H0. lia.
  - dump_pre_spatial. cancel.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_128_spec.
      assert (Hi_eq: i = Zlength input_l).
      { rewrite H0 in H. lia. }
      rewrite Hi_eq in *.
      assert (Hnonempty: Zlength input_l <> 0) by lia.
      destruct input_l; [lia|].
      simpl.
      match goal with
      | H: prod_signs_prefix (Zlength (z :: input_l)) (z :: input_l) ?s ?p |- _ =>
          unfold prod_signs_prefix in H; destruct H as [[_ _] [Hsum_eq Hprods_eq]]
      end.
      rewrite Hsum_eq, Hprods_eq.
      rewrite sum_abs_prefix_Zlength.
      rewrite prod_sgn_prefix_Zlength.
      reflexivity.
    + dump_pre_spatial. cancel.
  - dump_pre_spatial. cancel.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures.
    + dump_pre_spatial. unfold problem_128_spec.
      assert (Hnil: input_l = []).
      { rewrite <- H2 in H. apply Zlength_zero_iff in H. assumption. }
      subst input_l. simpl. reflexivity.
    + dump_pre_spatial. cancel.
  - dump_pre_spatial. cancel.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  pre_process.
  match goal with
  | H: prod_signs_int_range ?l |- _ =>
      unfold prod_signs_int_range in H; destruct H as [Hrange Hsum]
  end.
  split_pures.
  - dump_pre_spatial.
    rewrite H0 in *.
    apply Hrange.
    split; [lia|].
    rewrite H0. assumption.
  - dump_pre_spatial.
    rewrite H0 in *.
    apply Hrange.
    split; [lia|].
    rewrite H0. assumption.
Qed.
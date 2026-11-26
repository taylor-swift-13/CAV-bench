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
From SimpleC.EE.CAV.verify_20260621_10575417072_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p078_hex_key.
Local Open Scope sac.

(** Helper lemmas about lists and the mathematical spec. **)

Lemma Znth_overflow : forall (i : Z) (l : list Z) (d : Z),
  i >= Zlength l -> Znth i l d = d.
Proof.
  intros. unfold Znth. apply nth_overflow. rewrite Zlength_correct in H. lia.
Qed.

Lemma Znth_app_l_neq_default : forall (i : Z) (l : list Z) (d : Z),
  0 <= i -> Znth i l d <> d -> Znth i (l ++ d :: nil) d = Znth i l d.
Proof.
  intros. destruct (Z_lt_ge_dec i (Zlength l)).
  - apply app_Znth1. lia.
  - exfalso. apply H0. apply Znth_overflow. lia.
Qed.

Lemma count_prime_hex_list_nonneg : forall (l : list Z),
  0 <= count_prime_hex_list l.
Proof.
  induction l; simpl; try lia.
  destruct (is_prime_hex a); lia.
Qed.

Lemma count_prime_hex_list_bound : forall (l : list Z),
  count_prime_hex_list l <= Zlength l.
Proof.
  induction l.
  - simpl. rewrite Zlength_nil. lia.
  - simpl. rewrite Zlength_cons.
    destruct (is_prime_hex a); lia.
Qed.

Lemma count_prime_hex_upto_bound : forall (i : Z) (l : list Z),
  0 <= i ->
  0 <= count_prime_hex_upto i l <= i.
Proof.
  intros. unfold count_prime_hex_upto.
  split.
  - apply count_prime_hex_list_nonneg.
  - transitivity (Zlength (firstn (Z.to_nat i) l)).
    + apply count_prime_hex_list_bound.
    + rewrite Zlength_correct. rewrite length_firstn. lia.
Qed.

Lemma count_prime_hex_list_app : forall (l1 l2 : list Z),
  count_prime_hex_list (l1 ++ l2) =
  count_prime_hex_list l1 + count_prime_hex_list l2.
Proof.
  induction l1; simpl; intros.
  - lia.
  - rewrite IHl1. lia.
Qed.

Lemma count_prime_hex_upto_step : forall (i : Z) (l : list Z),
  0 <= i ->
  count_prime_hex_upto (i + 1) l =
  count_prime_hex_upto i l + (if is_prime_hex (Znth i l 0) then 1 else 0).
Proof.
  intros. destruct (Z_lt_ge_dec i (Zlength l)) as [Hlt | Hge].
  - unfold count_prime_hex_upto.
    assert (Hsplit :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
    {
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; auto).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; auto).
      replace (Znth i l 0 :: nil) with (sublist i (i + 1) l).
      + apply sublist_split; lia.
      + rewrite (sublist_single 0 i l) by lia. auto.
    }
    rewrite Hsplit. rewrite count_prime_hex_list_app. simpl. lia.
  - unfold count_prime_hex_upto.
    assert (H1 : firstn (Z.to_nat (i + 1)) l = l).
    { apply firstn_all2. rewrite Zlength_correct in Hge. lia. }
    assert (H2 : firstn (Z.to_nat i) l = l).
    { apply firstn_all2. rewrite Zlength_correct in Hge. lia. }
    rewrite H1, H2.
    assert (Hnth : Znth i l 0 = 0).
    { apply Znth_overflow. lia. }
    rewrite Hnth.
    assert (Hfalse : is_prime_hex 0 = false)
      by (unfold is_prime_hex; reflexivity).
    rewrite Hfalse. lia.
Qed.

Lemma count_prime_hex_upto_full : forall (l : list Z),
  count_prime_hex_upto (Zlength l) l = count_prime_hex_list l.
Proof.
  intros. unfold count_prime_hex_upto.
  rewrite Zlength_correct. rewrite Nat2Z.id. rewrite firstn_all. auto.
Qed.

Ltac solve_count_bound :=
  match goal with
  | Hout : ?out = count_prime_hex_upto ?i ?l |- _ =>
    rewrite Hout;
    pose proof (count_prime_hex_upto_bound i l ltac:(lia));
    lia
  end.

Ltac solve_prime_step val :=
  match goal with
  | Hout : ?out = count_prime_hex_upto ?i ?l |- _ =>
    rewrite Hout;
    rewrite (count_prime_hex_upto_step i l ltac:(lia));
    assert (Hprime : is_prime_hex (Znth i l 0) = true)
      by (match goal with
          | Hv : Znth i l 0 = val |- _ => rewrite Hv in *
          end;
          unfold is_prime_hex; simpl; reflexivity);
    rewrite Hprime; lia
  end.

(** Proofs of the manually generated VCs. **)

Lemma proof_of_p078_hex_key_safety_wit_9 : p078_hex_key_safety_wit_9.
Proof.
  pre_process. split_pures.
  all: dump_pre_spatial; try lia.
  all: solve_count_bound.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_11 : p078_hex_key_safety_wit_11.
Proof.
  pre_process. split_pures.
  all: dump_pre_spatial; try lia.
  all: solve_count_bound.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_13 : p078_hex_key_safety_wit_13.
Proof.
  pre_process. split_pures.
  all: dump_pre_spatial; try lia.
  all: solve_count_bound.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_15 : p078_hex_key_safety_wit_15.
Proof.
  pre_process. split_pures.
  all: dump_pre_spatial; try lia.
  all: solve_count_bound.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_17 : p078_hex_key_safety_wit_17.
Proof.
  pre_process. split_pures.
  all: dump_pre_spatial; try lia.
  all: solve_count_bound.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_19 : p078_hex_key_safety_wit_19.
Proof.
  pre_process. split_pures.
  all: dump_pre_spatial; try lia.
  all: solve_count_bound.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - rewrite H. cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    unfold count_prime_hex_upto. simpl. auto.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    solve_prime_step 68.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    solve_prime_step 55.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    solve_prime_step 51.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    solve_prime_step 50.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    solve_prime_step 53.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    solve_prime_step 66.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    assert (Hzi : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
    { apply Znth_app_l_neq_default; auto.
      all: try (apply H13; lia). }
    rewrite Hzi in *.
    match goal with
    | Hout : ?out = count_prime_hex_upto ?i ?l |- _ =>
      rewrite Hout;
      rewrite (count_prime_hex_upto_step i l ltac:(lia));
      assert (Hprime : is_prime_hex (Znth i l 0) = false)
        by (unfold is_prime_hex;
            rewrite (proj2 (Z.eqb_neq (Znth i l 0) 50) H4);
            rewrite (proj2 (Z.eqb_neq (Znth i l 0) 51) H3);
            rewrite (proj2 (Z.eqb_neq (Znth i l 0) 53) H2);
            rewrite (proj2 (Z.eqb_neq (Znth i l 0) 55) H1);
            rewrite (proj2 (Z.eqb_neq (Znth i l 0) 66) H0);
            rewrite (proj2 (Z.eqb_neq (Znth i l 0) 68) H);
            simpl; reflexivity);
      rewrite Hprime; lia
    end.
Qed.

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength. Intros_p Hlen.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    rewrite H6.
    assert (Hi : i = len) by lia. subst i.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in Hlen. rewrite Zlength_cons, Zlength_nil in Hlen. lia. }
    rewrite <- HZlen. unfold problem_78_spec. apply count_prime_hex_upto_full.
Qed.

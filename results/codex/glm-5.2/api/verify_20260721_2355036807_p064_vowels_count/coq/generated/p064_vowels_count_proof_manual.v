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
From SimpleC.EE.CAV.verify_20260721_2355036807_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma count_regular_vowels_list_app : forall (l1 l2 : list Z),
  count_regular_vowels_list (l1 ++ l2) = count_regular_vowels_list l1 + count_regular_vowels_list l2.
Proof. induction l1 as [| a l1' IHl1]; intros l2; simpl. - reflexivity. - rewrite IHl1. destruct (is_regular_vowel a); lia. Qed.

Lemma count_regular_vowels_list_nonneg : forall l, 0 <= count_regular_vowels_list l.
Proof. induction l as [| a l' IHl]; simpl. - lia. - destruct (is_regular_vowel a); lia. Qed.

Lemma Zlength_cons_local : forall {A} (a : A) (l : list A), Zlength (a :: l) = Z.succ (Zlength l).
Proof. intros A a l. rewrite !Zlength_correct. change (length (a :: l)) with (S (length l)). rewrite Nat2Z.inj_succ. lia. Qed.

Lemma count_regular_vowels_list_le_length : forall l, count_regular_vowels_list l <= Zlength l.
Proof. induction l as [| a l' IHl]. - rewrite Zlength_nil. simpl. lia. - simpl. rewrite Zlength_cons_local. destruct (is_regular_vowel a); lia. Qed.

Lemma firstn_succ_split : forall (A : Type) (n : nat) (l : list A) (d : A),
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ cons (nth n l d) nil.
Proof. intros A n l d Hlt. generalize dependent n. induction l as [| a l' IHl]; intros n Hlt.
  - simpl in Hlt. inversion Hlt. - destruct n as [| n']. + simpl. reflexivity.
  + simpl. simpl in Hlt. f_equal. apply IHl. lia. Qed.

Lemma count_regular_vowels_upto_nonneg : forall i l, 0 <= count_regular_vowels_upto i l.
Proof. intros. unfold count_regular_vowels_upto. apply count_regular_vowels_list_nonneg. Qed.

Lemma count_regular_vowels_upto_le : forall i l, 0 <= i -> count_regular_vowels_upto i l <= i.
Proof. intros i l Hi. unfold count_regular_vowels_upto.
  apply Z.le_trans with (Zlength (firstn (Z.to_nat i) l)).
  - apply count_regular_vowels_list_le_length.
  - rewrite Zlength_correct. assert (Hle_nat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat) by apply firstn_le_length.
    apply Nat2Z.inj_le in Hle_nat. rewrite Z2Nat.id in Hle_nat by exact Hi. exact Hle_nat. Qed.

Lemma count_regular_vowels_upto_step : forall i l, 0 <= i -> i < Zlength l ->
  count_regular_vowels_upto (i + 1) l =
  count_regular_vowels_upto i l + (if is_regular_vowel (Znth i l 0) then 1 else 0).
Proof. intros i l Hi Hlen. unfold count_regular_vowels_upto, Znth.
  replace (i + 1) with (Z.succ i) by lia. rewrite (Z2Nat.inj_succ i Hi).
  assert (Hnlen : (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in Hlen. apply Nat2Z.inj_lt. rewrite (Z2Nat.id i Hi). exact Hlen. }
  rewrite (firstn_succ_split Z (Z.to_nat i) l 0 Hnlen). rewrite count_regular_vowels_list_app. simpl.
  destruct (is_regular_vowel (nth (Z.to_nat i) l 0)); lia. Qed.

Lemma count_regular_vowels_upto_full : forall l,
  count_regular_vowels_upto (Zlength l) l = count_regular_vowels_list l.
Proof. intros l. unfold count_regular_vowels_upto.
  rewrite Zlength_correct. rewrite Nat2Z.id. rewrite firstn_all. reflexivity. Qed.

Lemma Znth_app_cons_zero : forall l i, 0 <= i -> i < Zlength l ->
  Znth i (l ++ cons 0 nil) 0 = Znth i l 0.
Proof. intros l i Hi Hlen. unfold Znth. rewrite (Zlength_correct l) in Hlen.
  apply app_nth1. apply Nat2Z.inj_lt. rewrite (Z2Nat.id i Hi). exact Hlen. Qed.

Lemma is_regular_vowel_not_vowel : forall v,
  v <> 97 -> v <> 101 -> v <> 105 -> v <> 111 -> v <> 117 ->
  v <> 65 -> v <> 69 -> v <> 73 -> v <> 79 -> v <> 85 -> is_regular_vowel v = false.
Proof. intros v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. unfold is_regular_vowel.
  destruct (Z.eqb v 97) eqn:E1; [apply Z.eqb_eq in E1; congruence |]. destruct (Z.eqb v 101) eqn:E2; [apply Z.eqb_eq in E2; congruence |].
  destruct (Z.eqb v 105) eqn:E3; [apply Z.eqb_eq in E3; congruence |]. destruct (Z.eqb v 111) eqn:E4; [apply Z.eqb_eq in E4; congruence |].
  destruct (Z.eqb v 117) eqn:E5; [apply Z.eqb_eq in E5; congruence |]. destruct (Z.eqb v 65) eqn:E6; [apply Z.eqb_eq in E6; congruence |].
  destruct (Z.eqb v 69) eqn:E7; [apply Z.eqb_eq in E7; congruence |]. destruct (Z.eqb v 73) eqn:E8; [apply Z.eqb_eq in E8; congruence |].
  destruct (Z.eqb v 79) eqn:E9; [apply Z.eqb_eq in E9; congruence |]. destruct (Z.eqb v 85) eqn:E10; [apply Z.eqb_eq in E10; congruence |].
  reflexivity. Qed.

(* ===== Safety VCs ===== *)

Ltac solve_safety :=
  pre_process;
  lazymatch goal with
  | [ H : ?cv = count_regular_vowels_upto ?iv ?lv |- _ ] =>
    assert (Hcge : 0 <= cv) by (rewrite H; apply count_regular_vowels_upto_nonneg);
    assert (Hcle : cv <= iv) by (rewrite H; apply count_regular_vowels_upto_le; assumption);
    split_pures; dump_pre_spatial; lia
  end.

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51. Proof. solve_safety. Qed.
Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53. Proof. solve_safety. Qed.

Ltac cancel_ca :=
  lazymatch goal with
  | [ |- context[CharArray.full ?sp ?nn ?ll] ] => cancel (CharArray.full sp nn ll)
  end.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process; unfold count_regular_vowels_upto;
  split_pure_spatial;
  [ lazymatch goal with
    | [ H : ?a = ?b |- context[?a] ] => rewrite H; cancel
    end
  | split_pures; dump_pre_spatial; simpl; try reflexivity; try lia; try assumption ].
Qed.

Ltac solve_preserve_vowel :=
  pre_process;
  lazymatch goal with
  | [ Hnth : Znth ?iv (?lv ++ cons 0 nil) 0 = ?vv,
      Hcv : ?cv = count_regular_vowels_upto ?iv ?lv,
      Hi0 : 0 <= ?iv,
      Hzlen : Zlength ?lv = ?n,
      Hiltn : ?iv < ?n |- _ ] =>
    assert (Hizlen : iv < Zlength lv) by (rewrite Hzlen; exact Hiltn);
    assert (Hiznth : Znth iv lv 0 = vv)
      by (rewrite <- (Znth_app_cons_zero lv iv Hi0 Hizlen); exact Hnth);
    assert (Hstep : count_regular_vowels_upto (iv + 1) lv = cv + 1)
      by (rewrite (count_regular_vowels_upto_step iv lv Hi0 Hizlen); rewrite <- Hcv;
          rewrite Hiznth; simpl; reflexivity);
    rewrite Hstep;
    split_pure_spatial;
    [ cancel_ca | split_pures; dump_pre_spatial; first [ assumption | lia | reflexivity ] ]
  end.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9. Proof. solve_preserve_vowel. Qed.
Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10. Proof. solve_preserve_vowel. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process;
  lazymatch goal with
  | [ Hcv : ?cv = count_regular_vowels_upto ?iv ?lv,
      Hi0 : 0 <= ?iv,
      Hzlen : Zlength ?lv = ?n,
      Hiltn : ?iv < ?n |- _ ] =>
    assert (Hizlen : iv < Zlength lv) by (rewrite Hzlen; exact Hiltn);
    lazymatch goal with
    | [ Hn1 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v1,
        Hn2 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v2,
        Hn3 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v3,
        Hn4 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v4,
        Hn5 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v5,
        Hn6 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v6,
        Hn7 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v7,
        Hn8 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v8,
        Hn9 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v9,
        Hn10 : Znth ?iv (?lv ++ cons 0 nil) 0 <> ?v10 |- _ ] =>
      assert (Hiznth : Znth iv lv 0 = Znth iv (lv ++ cons 0 nil) 0)
        by (symmetry; apply Znth_app_cons_zero; [exact Hi0 | exact Hizlen]);
      assert (Hnvowel : is_regular_vowel (Znth iv lv 0) = false)
        by (rewrite Hiznth; apply is_regular_vowel_not_vowel; assumption);
      assert (Hstep : count_regular_vowels_upto (iv + 1) lv = cv)
        by (rewrite (count_regular_vowels_upto_step iv lv Hi0 Hizlen); rewrite <- Hcv;
            rewrite Hnvowel; simpl; lia);
      rewrite Hstep;
      split_pure_spatial;
      [ cancel_ca | split_pures; dump_pre_spatial; first [ assumption | lia | reflexivity ] ]
    end
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process;
  lazymatch goal with
  | [ Hcv : ?cv = count_regular_vowels_upto ?iv ?lv,
      Hzlen : Zlength ?lv = ?n,
      Higte : ?iv >= ?n, Hilen : ?iv <= ?n,
      Hpos : ?n > 0,
      Hy : Znth (?n - 1) (?lv ++ cons 0 nil) 0 = ?val |- _ ] =>
    assert (Hieq : iv = n) by lia;
    assert (Hizlen : 0 <= n - 1 < Zlength lv) by (rewrite Hzlen; lia);
    assert (Hy2 : Znth (n - 1) lv 0 = val)
      by (rewrite <- (Znth_app_cons_zero lv (n - 1) (proj1 Hizlen) (proj2 Hizlen)); exact Hy);
    assert (Hfull : count_regular_vowels_upto n lv = count_regular_vowels_list lv) by (rewrite <- Hzlen; apply count_regular_vowels_upto_full);
    assert (Hceq : cv = count_regular_vowels_list lv)
      by (rewrite <- Hfull; rewrite <- Hieq; exact Hcv);
    unfold problem_64_spec, last_y_add in *;
    split_pure_spatial;
    [ cancel_ca
    | split_pures; dump_pre_spatial;
      first [ assumption
            | simpl; rewrite Hzlen, Hy2, <- Hceq;
              destruct (Z.eqb n 0) eqn:En; [apply Z.eqb_eq in En; lia |];
              cbn; lia ] ]
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process;
  lazymatch goal with
  | [ Hcv : ?cv = count_regular_vowels_upto ?iv ?lv,
      Hzlen : Zlength ?lv = ?n,
      Higte : ?iv >= ?n, Hilen : ?iv <= ?n,
      Hpos : ?n > 0,
      Hy : Znth (?n - 1) (?lv ++ cons 0 nil) 0 = ?val |- _ ] =>
    assert (Hieq : iv = n) by lia;
    assert (Hizlen : 0 <= n - 1 < Zlength lv) by (rewrite Hzlen; lia);
    assert (Hy2 : Znth (n - 1) lv 0 = val)
      by (rewrite <- (Znth_app_cons_zero lv (n - 1) (proj1 Hizlen) (proj2 Hizlen)); exact Hy);
    assert (Hfull : count_regular_vowels_upto n lv = count_regular_vowels_list lv) by (rewrite <- Hzlen; apply count_regular_vowels_upto_full);
    assert (Hceq : cv = count_regular_vowels_list lv)
      by (rewrite <- Hfull; rewrite <- Hieq; exact Hcv);
    unfold problem_64_spec, last_y_add in *;
    split_pure_spatial;
    [ cancel_ca
    | split_pures; dump_pre_spatial;
      first [ assumption
            | simpl; rewrite Hzlen, Hy2, <- Hceq;
              destruct (Z.eqb n 0) eqn:En; [apply Z.eqb_eq in En; lia |];
              cbn; lia ] ]
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process;
  lazymatch goal with
  | [ Hcv : ?cv = count_regular_vowels_upto ?iv ?lv,
      Hzlen : Zlength ?lv = ?n,
      Higte : ?iv >= ?n, Hilen : ?iv <= ?n,
      Hle0 : ?n <= 0 |- _ ] =>
    assert (Hieq : iv = n) by lia;
    assert (Hn0 : n = 0) by lia;
    assert (Hl0 : lv = nil) by (apply Zlength_nil_inv; rewrite Hzlen; exact Hn0);
    assert (Hceq : cv = 0)
      by (rewrite Hieq, Hn0 in Hcv; rewrite Hcv;
          unfold count_regular_vowels_upto; simpl; reflexivity);
    unfold problem_64_spec, last_y_add in *;
    split_pure_spatial;
    [ cancel_ca
    | split_pures; dump_pre_spatial;
      first [ assumption
            | rewrite Hl0; simpl; rewrite Hceq; lia ] ]
  end.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process;
  lazymatch goal with
  | [ Hcv : ?cv = count_regular_vowels_upto ?iv ?lv,
      Hzlen : Zlength ?lv = ?n,
      Higte : ?iv >= ?n, Hilen : ?iv <= ?n,
      Hpos : ?n > 0,
      Hny1 : Znth (?n - 1) (?lv ++ cons 0 nil) 0 <> 89,
      Hny2 : Znth (?n - 1) (?lv ++ cons 0 nil) 0 <> 121 |- _ ] =>
    assert (Hieq : iv = n) by lia;
    assert (Hizlen : 0 <= n - 1 < Zlength lv) by (rewrite Hzlen; lia);
    assert (Hz : Znth (n - 1) lv 0 = Znth (n - 1) (lv ++ cons 0 nil) 0)
      by (symmetry; apply Znth_app_cons_zero; [lia | exact (proj2 Hizlen)]);
    assert (Hfull : count_regular_vowels_upto n lv = count_regular_vowels_list lv) by (rewrite <- Hzlen; apply count_regular_vowels_upto_full);
    assert (Hceq : cv = count_regular_vowels_list lv)
      by (rewrite <- Hfull; rewrite <- Hieq; exact Hcv);
    unfold problem_64_spec, last_y_add in *;
    split_pure_spatial;
    [ cancel_ca
    | split_pures; dump_pre_spatial;
      first [ assumption
            | simpl; rewrite Hzlen; rewrite Hz in *; rewrite <- Hceq;
              destruct (Z.eqb n 0) eqn:En; [apply Z.eqb_eq in En; lia |];
              unfold is_y in *;
              destruct (Z.eqb (Znth (n - 1) (lv ++ cons 0 nil) 0) 121) eqn:E121;
                [apply Z.eqb_eq in E121; contradiction | simpl];
              destruct (Z.eqb (Znth (n - 1) (lv ++ cons 0 nil) 0) 89) eqn:E89;
                [apply Z.eqb_eq in E89; contradiction | simpl; lia] ] ]
  end.
Qed.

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
From SimpleC.EE.CAV.verify_20260609_1041108037_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_1 : p066_digitSum_safety_wit_1.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_2 : p066_digitSum_safety_wit_2.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_3 : p066_digitSum_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_4 : p066_digitSum_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_6 : p066_digitSum_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_7 : p066_digitSum_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_8 : p066_digitSum_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  cbn [sum_upper_upto sum_upper_list].
  lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  remember (nth (Z.to_nat i) l 0) as a eqn:Ha.
  assert (Hsum_app : forall x y : list Z, sum_upper_list (x ++ y) = sum_upper_list x + sum_upper_list y).
  { induction x as [|x xs IH]; simpl; intros; lia. }
  assert (Hlt : (Z.to_nat i < length l)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Nat2Z.id.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error l (Z.to_nat i) = Some a).
  { subst a.
    apply nth_error_nth'.
    exact Hlt.
  }
  apply nth_error_split in Hnth.
  destruct Hnth as [l1 [l2 [Hl Hlen]]].
  assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper a then a else 0)).
  { unfold sum_upper_upto, sum_upper_list.
    rewrite Z2Nat.inj_succ by lia.
    rewrite Hl.
    replace (Z.to_nat i) with (length l1) by lia.
    rewrite firstn_app_2.
    simpl.
    rewrite Hsum_app.
    simpl.
    replace (length l1 + 1)%nat with (S (length l1)) by lia.
    rewrite firstn_app_2.
    simpl.
    rewrite Hsum_app.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  assert (His : is_upper a = true).
  { unfold is_upper.
    rewrite Z.leb_le by (
      subst a;
      rewrite Ha;
      lia
    ).
    rewrite Z.leb_le by (
      subst a;
      rewrite Ha;
      lia
    ).
    reflexivity.
  }
  rewrite His.
  lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  remember (nth (Z.to_nat i) l 0) as a eqn:Ha.
  assert (Hsum_app : forall x y : list Z, sum_upper_list (x ++ y) = sum_upper_list x + sum_upper_list y).
  { induction x as [|x xs IH]; simpl; intros; lia. }
  assert (Hlt : (Z.to_nat i < length l)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Nat2Z.id.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error l (Z.to_nat i) = Some a).
  { subst a.
    apply nth_error_nth'.
    exact Hlt.
  }
  apply nth_error_split in Hnth.
  destruct Hnth as [l1 [l2 [Hl Hlen]]].
  assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper a then a else 0)).
  { unfold sum_upper_upto, sum_upper_list.
    rewrite Z2Nat.inj_succ by lia.
    rewrite Hl.
    replace (Z.to_nat i) with (length l1) by lia.
    rewrite firstn_app_2.
    simpl.
    rewrite Hsum_app.
    simpl.
    replace (length l1 + 1)%nat with (S (length l1)) by lia.
    rewrite firstn_app_2.
    simpl.
    rewrite Hsum_app.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  assert (His : is_upper a = false).
  { unfold is_upper.
    rewrite Z.leb_gt by (
      subst a;
      rewrite Ha;
      lia
    ).
    simpl.
    reflexivity.
  }
  rewrite His.
  lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pures.
  remember (nth (Z.to_nat i) l 0) as a eqn:Ha.
  assert (Hsum_app : forall x y : list Z, sum_upper_list (x ++ y) = sum_upper_list x + sum_upper_list y).
  { induction x as [|x xs IH]; simpl; intros; lia. }
  assert (Hlt : (Z.to_nat i < length l)%nat).
  { apply Nat2Z.inj_lt.
    rewrite Nat2Z.id.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hnth : nth_error l (Z.to_nat i) = Some a).
  { subst a.
    apply nth_error_nth'.
    exact Hlt.
  }
  apply nth_error_split in Hnth.
  destruct Hnth as [l1 [l2 [Hl Hlen]]].
  assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper a then a else 0)).
  { unfold sum_upper_upto, sum_upper_list.
    rewrite Z2Nat.inj_succ by lia.
    rewrite Hl.
    replace (Z.to_nat i) with (length l1) by lia.
    rewrite firstn_app_2.
    simpl.
    rewrite Hsum_app.
    simpl.
    replace (length l1 + 1)%nat with (S (length l1)) by lia.
    rewrite firstn_app_2.
    simpl.
    rewrite Hsum_app.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  assert (His : is_upper a = false).
  { unfold is_upper.
    rewrite Z.leb_le by (
      subst a;
      rewrite Ha;
      lia
    ).
    rewrite Z.leb_gt by (
      subst a;
      rewrite Ha;
      lia
    ).
    simpl.
    reflexivity.
  }
  rewrite His.
  lia.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pures.
  match goal with
  | Hsum : sum = sum_upper_upto i l |- _ =>
      rewrite Hsum
  end.
  assert (Hi : i = len) by lia.
  subst i.
  unfold sum_upper_upto, sum_upper_list.
  assert (Hlen : Z.to_nat len = length l).
  { apply Nat2Z.inj.
    rewrite Nat2Z.id.
    rewrite Zlength_correct in *.
    lia.
  }
  rewrite Hlen.
  rewrite firstn_all2 by lia.
  lia.
Qed.

Lemma proof_of_p066_digitSum_partial_solve_wit_1_pure : p066_digitSum_partial_solve_wit_1_pure.
Proof.
  pre_process.
  split_pures.
  lia.
Qed.

Lemma proof_of_p066_digitSum_partial_solve_wit_1 : p066_digitSum_partial_solve_wit_1.
Proof.
  pre_process.
  split_pures.
  entailer!.
Qed.

Lemma proof_of_p066_digitSum_partial_solve_wit_2 : p066_digitSum_partial_solve_wit_2.
Proof.
  pre_process.
  split_pures.
  entailer!.
Qed.

Lemma proof_of_p066_digitSum_partial_solve_wit_3 : p066_digitSum_partial_solve_wit_3.
Proof.
  pre_process.
  split_pures.
  entailer!.
Qed.

Lemma proof_of_p066_digitSum_partial_solve_wit_4 : p066_digitSum_partial_solve_wit_4.
Proof.
  pre_process.
  split_pures.
  entailer!.
Qed.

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
From SimpleC.EE.CAV.verify_20260618_21240323897_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p144_simplify string_bridge.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  unfold ascii_range in H16.
  unfold fraction_values_safe in H20.
  assert (Hbyte : 0 <= Znth i (app lx (cons 0 nil)) 0 < 256).
  {
    rewrite app_Znth1 by (rewrite H13; simpl; lia).
    apply H16. rewrite H13. lia.
  }
  split_pures.
  - apply (dump_spatial_left _
      (((a * 10) + (Znth i (app lx (cons 0 nil)) 0 - 48)) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= ((a * 10) + (Znth i (app lx (cons 0 nil)) 0 - 48)))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  end.
  assert (Hbyte : 0 <= Znth i (app lx (cons 0 nil)) 0 < 256).
  {
    rewrite app_Znth1 by (rewrite H13; simpl; lia).
    apply H16. rewrite H13. lia.
  }
  split_pures.
  - apply (dump_spatial_left _
      ((Znth i (app lx (cons 0 nil)) 0 - 48) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= (Znth i (app lx (cons 0 nil)) 0 - 48))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((a * 10) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _ (INT_MIN <= (a * 10))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_13 : p144_simplify_safety_wit_13.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_parts _ _ _ _ |- _ => unfold fraction_parts in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((sx + 1) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _ (INT_MIN <= (sx + 1))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  assert (Hbyte : 0 <= Znth i (app lx (cons 0 nil)) 0 < 256).
  {
    rewrite app_Znth1 by (rewrite H13; simpl; lia).
    apply H16. rewrite H13. lia.
  }
  split_pures.
  - apply (dump_spatial_left _
      (((b * 10) + (Znth i (app lx (cons 0 nil)) 0 - 48)) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= ((b * 10) + (Znth i (app lx (cons 0 nil)) 0 - 48)))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  end.
  assert (Hbyte : 0 <= Znth i (app lx (cons 0 nil)) 0 < 256).
  {
    rewrite app_Znth1 by (rewrite H13; simpl; lia).
    apply H16. rewrite H13. lia.
  }
  split_pures.
  - apply (dump_spatial_left _
      ((Znth i (app lx (cons 0 nil)) 0 - 48) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= (Znth i (app lx (cons 0 nil)) 0 - 48))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((b * 10) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _ (INT_MIN <= (b * 10))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  assert (Hbyte : 0 <= Znth i (app ln (cons 0 nil)) 0 < 256).
  {
    match goal with
    | Hlen: Zlength ln = lenn,
      Hasc: (forall j : Z, 0 <= j < Zlength ln -> 0 <= Znth j ln 0 < 256) |- _ =>
        rewrite app_Znth1 by (rewrite Hlen; simpl; lia);
        apply Hasc;
        rewrite Hlen;
        lia
    end.
  }
  split_pures.
  - apply (dump_spatial_left _
      (((c * 10) + (Znth i (app ln (cons 0 nil)) 0 - 48)) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= ((c * 10) + (Znth i (app ln (cons 0 nil)) 0 - 48)))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  end.
  assert (Hbyte : 0 <= Znth i (app ln (cons 0 nil)) 0 < 256).
  {
    match goal with
    | Hlen: Zlength ln = lenn,
      Hasc: (forall j : Z, 0 <= j < Zlength ln -> 0 <= Znth j ln 0 < 256) |- _ =>
        rewrite app_Znth1 by (rewrite Hlen; simpl; lia);
        apply Hasc;
        rewrite Hlen;
        lia
    end.
  }
  split_pures.
  - apply (dump_spatial_left _
      ((Znth i (app ln (cons 0 nil)) 0 - 48) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= (Znth i (app ln (cons 0 nil)) 0 - 48))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((c * 10) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _ (INT_MIN <= (c * 10))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_29 : p144_simplify_safety_wit_29.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_parts _ _ _ _ |- _ => unfold fraction_parts in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((sn + 1) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _ (INT_MIN <= (sn + 1))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  assert (Hbyte : 0 <= Znth i (app ln (cons 0 nil)) 0 < 256).
  {
    match goal with
    | Hlen: Zlength ln = lenn,
      Hasc: (forall j : Z, 0 <= j < Zlength ln -> 0 <= Znth j ln 0 < 256) |- _ =>
        rewrite app_Znth1 by (rewrite Hlen; simpl; lia);
        apply Hasc;
        rewrite Hlen;
        lia
    end.
  }
  split_pures.
  - apply (dump_spatial_left _
      (((d * 10) + (Znth i (app ln (cons 0 nil)) 0 - 48)) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= ((d * 10) + (Znth i (app ln (cons 0 nil)) 0 - 48)))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  repeat match goal with
  | H: ascii_range _ |- _ => unfold ascii_range in H
  end.
  assert (Hbyte : 0 <= Znth i (app ln (cons 0 nil)) 0 < 256).
  {
    match goal with
    | Hlen: Zlength ln = lenn,
      Hasc: (forall j : Z, 0 <= j < Zlength ln -> 0 <= Znth j ln 0 < 256) |- _ =>
        rewrite app_Znth1 by (rewrite Hlen; simpl; lia);
        apply Hasc;
        rewrite Hlen;
        lia
    end.
  }
  split_pures.
  - apply (dump_spatial_left _
      ((Znth i (app ln (cons 0 nil)) 0 - 48) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _
      (INT_MIN <= (Znth i (app ln (cons 0 nil)) 0 - 48))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((d * 10) <= INT_MAX)).
    lia.
  - apply (dump_spatial_left _ (INT_MIN <= (d * 10))).
    lia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((ax * cn) <= INT_MAX)).
    nia.
  - apply (dump_spatial_left _ (INT_MIN <= (ax * cn))).
    nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ ((bx * dn) <= INT_MAX)).
    nia.
  - apply (dump_spatial_left _ (INT_MIN <= (bx * dn))).
    nia.
Qed. 

Lemma proof_of_p144_simplify_safety_wit_39 : p144_simplify_safety_wit_39.
Proof.
  pre_process.
  repeat match goal with
  | H: fraction_values_safe _ _ _ _ |- _ => unfold fraction_values_safe in H
  end.
  split_pures.
  - apply (dump_spatial_left _ (((ax * cn) <> INT_MIN) \/ ((bx * dn) <> (-1)))).
    lia.
  - apply (dump_spatial_left _ ((bx * dn) <> 0)).
    lia.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Proof.
  pre_process.
  Exists 0.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
    cancel (((&("x_len"))) # Int |-> lenx).
    cancel (((&("i"))) # Int |-> 0).
  - split_pures.
    + apply (dump_spatial_left _ (0 = 0)). reflexivity.
    + apply (dump_spatial_left _ (0 <= sx)). unfold fraction_parts in H6. lia.
    + apply (dump_spatial_left _ (sx < lenx)). unfold fraction_parts in H6. lia.
    + apply (dump_spatial_left _ (0 = 0)). reflexivity.
    + apply (dump_spatial_left _ (0 = 0)). reflexivity.
    + apply (dump_spatial_left _ (0 = 0)). reflexivity.
    + apply (dump_spatial_left _ (0 = 0)). reflexivity.
    + apply (dump_spatial_left _ (0 <= lenx)). exact H.
    + apply (dump_spatial_left _ (lenx < INT_MAX)). exact H1.
    + apply (dump_spatial_left _ (0 <= lenn)). exact H2.
    + apply (dump_spatial_left _ (lenn < INT_MAX)). exact H3.
    + apply (dump_spatial_left _ (Zlength lx = lenx)). exact H4.
    + apply (dump_spatial_left _ (Zlength ln = lenn)). exact H5.
    + apply (dump_spatial_left _ (problem_144_pre lx ln)). exact H8.
    + apply (dump_spatial_left _ (ascii_range lx)). exact H9.
    + apply (dump_spatial_left _ (ascii_range ln)). exact H10.
    + apply (dump_spatial_left _ (fraction_parts lx sx ax bx)). exact H11.
    + apply (dump_spatial_left _ (fraction_parts ln sn cn dn)). exact H12.
    + apply (dump_spatial_left _ (fraction_values_safe ax bx cn dn)). exact H13.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  - apply (dump_spatial_left _ (0 <= 0)). lia.
  - apply (dump_spatial_left _ (0 <= sx)). unfold fraction_parts in H2. lia.
  - apply (dump_spatial_left _ (0 <= 0)). lia.
  - apply (dump_spatial_left _ (0 < lenx)). unfold fraction_parts in H2. lia.
  - apply (dump_spatial_left _ (0 = parse_digits (sublist 0 0 lx))). reflexivity.
  - apply (dump_spatial_left _ (0 <= 0)). lia.
  - apply (dump_spatial_left _ (0 <= ax)). unfold fraction_parts in H2. lia.
  - apply (dump_spatial_left _ (0 = 0)). reflexivity.
  - apply (dump_spatial_left _ (0 = 0)). reflexivity.
  - apply (dump_spatial_left _ (0 = 0)). reflexivity.
  - apply (dump_spatial_left _ (0 <= lenx)). exact H.
  - apply (dump_spatial_left _ (lenx < INT_MAX)). exact H1.
  - apply (dump_spatial_left _ (0 <= lenn)). exact H3.
  - apply (dump_spatial_left _ (lenn < INT_MAX)). exact H4.
  - apply (dump_spatial_left _ (Zlength lx = lenx)). exact H5.
  - apply (dump_spatial_left _ (Zlength ln = lenn)). exact H6.
  - apply (dump_spatial_left _ (problem_144_pre lx ln)). exact H7.
  - apply (dump_spatial_left _ (ascii_range lx)). exact H8.
  - apply (dump_spatial_left _ (ascii_range ln)). exact H9.
  - apply (dump_spatial_left _ (fraction_parts lx sx ax bx)). exact H2.
  - apply (dump_spatial_left _ (fraction_parts ln sn cn dn)). exact H10.
  - apply (dump_spatial_left _ (fraction_values_safe ax bx cn dn)). exact H11.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_9 : p144_simplify_entail_wit_9.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_10 : p144_simplify_entail_wit_10.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_11 : p144_simplify_entail_wit_11.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_12 : p144_simplify_entail_wit_12.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_14 : p144_simplify_entail_wit_14.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_15 : p144_simplify_entail_wit_15.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_16 : p144_simplify_entail_wit_16.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_17 : p144_simplify_entail_wit_17.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_18 : p144_simplify_entail_wit_18.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_19 : p144_simplify_entail_wit_19.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_entail_wit_20 : p144_simplify_entail_wit_20.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p144_simplify_partial_solve_wit_5_pure : p144_simplify_partial_solve_wit_5_pure.
Proof.
  pre_process.
Qed. 

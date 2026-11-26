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
From SimpleC.EE.CAV.verify_20260620_05425628279_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  unfold p067_fruit_distribution_safety_wit_12.
  pre_process.
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  rewrite app_Znth1 by lia.
  assert (Hp: (i < len /\ 48 <= Znth i l 0) /\ Znth i l 0 <= 57) by lia.
  destruct (H23 Hp) as [Hc | Hc]; [lia |].
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  unfold p067_fruit_distribution_safety_wit_14.
  pre_process.
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  assert (Hp: (i < len /\ 48 <= Znth i l 0) /\ Znth i l 0 <= 57) by lia.
  destruct (H23 Hp) as [Hc | Hc]; [lia |].
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_74 : p067_fruit_distribution_safety_wit_74.
Proof.
  pre_process; entailer!.
  all: assert (Hi: i = len) by lia; subst i;
       match goal with Hsafe: fruit_output_safe _ _ |- _ =>
         unfold fruit_output_safe in Hsafe; destruct Hsafe as [_ Hout]
       end;
       unfold fruit_output, fruit_final_num1, fruit_final_num2,
              fruit_flush_num1, fruit_flush_num2 in Hout;
       match goal with Hlen: Zlength _ = _ |- _ => rewrite Hlen in Hout end;
       match goal with Hcur: _ = fruit_cur_prefix _ _ |- _ => rewrite <- Hcur in Hout end;
       match goal with Hn1: _ = fruit_num1_prefix _ _ |- _ => rewrite <- Hn1 in Hout end;
       match goal with Hn2: _ = fruit_num2_prefix _ _ |- _ => rewrite <- Hn2 in Hout end;
       unfold fruit_commit_num1, fruit_commit_num2 in Hout;
       replace (Z.leb 0 cur) with true in Hout by (symmetry; apply Z.leb_le; lia);
       replace (Z.ltb num1 0) with true in Hout by (symmetry; apply Z.ltb_lt; lia);
       replace (Z.ltb num2 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       replace (Z.ltb cur 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       simpl in Hout;
       try (replace (Z.ltb num1 0) with true in Hout by (symmetry; apply Z.ltb_lt; lia));
       try (replace (Z.ltb num2 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       try (replace (Z.ltb cur 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       simpl in Hout; unfold int_min, int_max in Hout; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_75 : p067_fruit_distribution_safety_wit_75.
Proof.
  pre_process; entailer!.
  all: assert (Hi: i = len) by lia; subst i;
       match goal with Hsafe: fruit_output_safe _ _ |- _ =>
         unfold fruit_output_safe in Hsafe; destruct Hsafe as [_ Hout]
       end;
       unfold fruit_output, fruit_final_num1, fruit_final_num2,
              fruit_flush_num1, fruit_flush_num2 in Hout;
       match goal with Hlen: Zlength _ = _ |- _ => rewrite Hlen in Hout end;
       match goal with Hcur: _ = fruit_cur_prefix _ _ |- _ => rewrite <- Hcur in Hout end;
       match goal with Hn1: _ = fruit_num1_prefix _ _ |- _ => rewrite <- Hn1 in Hout end;
       match goal with Hn2: _ = fruit_num2_prefix _ _ |- _ => rewrite <- Hn2 in Hout end;
       unfold fruit_commit_num1, fruit_commit_num2 in Hout;
       replace (Z.leb 0 cur) with true in Hout by (symmetry; apply Z.leb_le; lia);
       replace (Z.ltb num1 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       replace (Z.ltb num2 0) with true in Hout by (symmetry; apply Z.ltb_lt; lia);
       replace (Z.ltb cur 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       simpl in Hout;
       try (replace (Z.ltb num1 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       try (replace (Z.ltb num2 0) with true in Hout by (symmetry; apply Z.ltb_lt; lia));
       try (replace (Z.ltb cur 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       simpl in Hout; unfold int_min, int_max in Hout; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_76 : p067_fruit_distribution_safety_wit_76.
Proof.
  pre_process; entailer!.
  all: assert (Hi: i = len) by lia; subst i;
       match goal with Hsafe: fruit_output_safe _ _ |- _ =>
         unfold fruit_output_safe in Hsafe; destruct Hsafe as [_ Hout]
       end;
       unfold fruit_output, fruit_final_num1, fruit_final_num2,
              fruit_flush_num1, fruit_flush_num2 in Hout;
       match goal with Hlen: Zlength _ = _ |- _ => rewrite Hlen in Hout end;
       match goal with Hcur: _ = fruit_cur_prefix _ _ |- _ => rewrite <- Hcur in Hout end;
       match goal with Hn1: _ = fruit_num1_prefix _ _ |- _ => rewrite <- Hn1 in Hout end;
       match goal with Hn2: _ = fruit_num2_prefix _ _ |- _ => rewrite <- Hn2 in Hout end;
       unfold fruit_commit_num1, fruit_commit_num2 in Hout;
       replace (Z.leb 0 cur) with true in Hout by (symmetry; apply Z.leb_le; lia);
       replace (Z.ltb num1 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       replace (Z.ltb num2 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       replace (Z.ltb cur 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       simpl in Hout;
       try (replace (Z.ltb num1 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       try (replace (Z.ltb num2 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       try (replace (Z.ltb cur 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       simpl in Hout; unfold int_min, int_max in Hout; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_77 : p067_fruit_distribution_safety_wit_77.
Proof.
  pre_process; entailer!.
  all: assert (Hi: i = len) by lia; subst i;
       match goal with Hsafe: fruit_output_safe _ _ |- _ =>
         unfold fruit_output_safe in Hsafe; destruct Hsafe as [_ Hout]
       end;
       unfold fruit_output, fruit_final_num1, fruit_final_num2,
              fruit_flush_num1, fruit_flush_num2 in Hout;
       match goal with Hlen: Zlength _ = _ |- _ => rewrite Hlen in Hout end;
       match goal with Hcur: _ = fruit_cur_prefix _ _ |- _ => rewrite <- Hcur in Hout end;
       match goal with Hn1: _ = fruit_num1_prefix _ _ |- _ => rewrite <- Hn1 in Hout end;
       match goal with Hn2: _ = fruit_num2_prefix _ _ |- _ => rewrite <- Hn2 in Hout end;
       unfold fruit_commit_num1, fruit_commit_num2 in Hout;
       replace (Z.leb 0 cur) with false in Hout by (symmetry; apply Z.leb_gt; lia);
       replace (Z.ltb num1 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       replace (Z.ltb num2 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia);
       simpl in Hout;
       try (replace (Z.ltb num1 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       try (replace (Z.ltb num2 0) with false in Hout by (symmetry; apply Z.ltb_ge; lia));
       try (replace (Z.ltb cur 0) with true in Hout by (symmetry; apply Z.ltb_lt; lia));
       simpl in Hout; unfold int_min, int_max in Hout; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_1 : p067_fruit_distribution_entail_wit_2_1.
Proof.
  pre_process.
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l =
      (num1, num2, cur * 10 + (Znth i l 0 - 48))).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H14, H15, H16.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H14, H15, H16. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, digit_value.
    replace (Z.leb 48 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 57) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb cur 0) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: cur * 10 + (Znth i l 0 - 48) = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcur_bound: 0 <= cur * 10 + (Znth i l 0 - 48) <= 2147483647) by lia.
  entailer!.
  - intros Hnext.
    rewrite app_Znth1 by lia.
    rewrite Hcurnext.
    destruct H11 as [_ Hdigit].
    unfold fruit_digit_update_safe in Hdigit.
    apply Hdigit.
    + rewrite H8; lia.
    + unfold is_digit; lia.
  - rewrite app_Znth1 by lia; lia.
  - rewrite app_Znth1 by lia; lia.
  - rewrite app_Znth1 by lia; exact Hcurnext.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_2 : p067_fruit_distribution_entail_wit_2_2.
Proof.
  pre_process.
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l =
      (num1, num2, 0 * 10 + (Znth i l 0 - 48))).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H14, H15, H16.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H14, H15, H16. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, digit_value.
    replace (Z.leb 48 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 57) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb cur 0) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: 0 * 10 + (Znth i l 0 - 48) = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcur_bound: 0 <= 0 * 10 + (Znth i l 0 - 48) <= 2147483647) by lia.
  entailer!.
  - intros Hnext.
    rewrite app_Znth1 by lia.
    rewrite Hcurnext.
    destruct H11 as [_ Hdigit].
    unfold fruit_digit_update_safe in Hdigit.
    apply Hdigit.
    + rewrite H8; lia.
    + unfold is_digit; lia.
  - rewrite app_Znth1 by lia; lia.
  - rewrite app_Znth1 by lia; lia.
  - rewrite app_Znth1 by lia; exact Hcurnext.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_3 : p067_fruit_distribution_entail_wit_2_3.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (num1, num2, -1)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H15, H16, H17.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H15, H16, H17. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: -1 = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_4 : p067_fruit_distribution_entail_wit_2_4.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (num1, num2, -1)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H16, H17, H18.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H16, H17, H18. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: -1 = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_5 : p067_fruit_distribution_entail_wit_2_5.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (num1, cur, -1)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H16, H17, H18.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H16, H17, H18. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: cur = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: -1 = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_6 : p067_fruit_distribution_entail_wit_2_6.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (num1, cur, -1)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H15, H16, H17.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H15, H16, H17. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: cur = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: -1 = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_7 : p067_fruit_distribution_entail_wit_2_7.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (cur, num2, -1)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H14, H15, H16.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H14, H15, H16. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: cur = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: -1 = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_8 : p067_fruit_distribution_entail_wit_2_8.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (cur, num2, -1)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H15, H16, H17.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H15, H16, H17. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: cur = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: -1 = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_9 : p067_fruit_distribution_entail_wit_2_9.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (num1, num2, cur)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H14, H15, H16.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H14, H15, H16. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: cur = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_10 : p067_fruit_distribution_entail_wit_2_10.
Proof.
  pre_process.
  repeat match goal with
  | Hx: context[Znth i (l ++ 0 :: nil) 0] |- _ => rewrite app_Znth1 in Hx by lia
  end.
  assert (Hnext_state: fruit_state_after_nat (Z.to_nat (i + 1)) l = (num1, num2, cur)).
  {
    unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix in H13, H14, H15.
    destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    simpl in H13, H14, H15. subst a b c.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))
      by (rewrite <- Z2Nat.inj_succ; lia).
    simpl. rewrite Z2Nat.id by lia. rewrite Hst.
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value.
    repeat match goal with
    | |- context[Z.leb ?x ?y] => destruct (Z.leb x y) eqn:?
    | |- context[Z.ltb ?x ?y] => destruct (Z.ltb x y) eqn:?
    | Hx: Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
    | Hx: Z.leb _ _ = false |- _ => apply Z.leb_gt in Hx
    | Hx: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in Hx
    | Hx: Z.ltb _ _ = false |- _ => apply Z.ltb_ge in Hx
    end; try lia; reflexivity.
  }
  assert (Hn1next: num1 = fruit_num1_prefix (i + 1) l)
    by (unfold fruit_num1_prefix; rewrite Hnext_state; reflexivity).
  assert (Hn2next: num2 = fruit_num2_prefix (i + 1) l)
    by (unfold fruit_num2_prefix; rewrite Hnext_state; reflexivity).
  assert (Hcurnext: cur = fruit_cur_prefix (i + 1) l)
    by (unfold fruit_cur_prefix; rewrite Hnext_state; reflexivity).
  entailer!.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_1 : p067_fruit_distribution_return_wit_1.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  unfold problem_67_pre in H9.
  destruct H9 as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]].
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - rewrite <- H8. rewrite Zlength_correct, Nat2Z.id. reflexivity.
  }
  assert (Hn1: fruit_num1_prefix len l = parse_digits s_apples)
    by (unfold fruit_num1_prefix; rewrite Hscan; reflexivity).
  rewrite Hn1 in H14.
  unfold parse_digits in H14.
  pose proof (Hparse_digits_nonneg s_apples 0 ltac:(lia) Hap).
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_2 : p067_fruit_distribution_return_wit_2.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  unfold problem_67_pre in H9.
  destruct H9 as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]].
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - rewrite <- H8. rewrite Zlength_correct, Nat2Z.id. reflexivity.
  }
  assert (Hn2: fruit_num2_prefix len l = parse_digits s_oranges)
    by (unfold fruit_num2_prefix; rewrite Hscan; reflexivity).
  rewrite Hn2 in H15.
  unfold parse_digits in H15.
  pose proof (Hparse_digits_nonneg s_oranges 0 ltac:(lia) Hor).
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_3 : p067_fruit_distribution_return_wit_3.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  unfold problem_67_pre in H10.
  destruct H10 as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]].
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - rewrite <- H9. rewrite Zlength_correct, Nat2Z.id. reflexivity.
  }
  assert (Hcur: fruit_cur_prefix len l = -1)
    by (unfold fruit_cur_prefix; rewrite Hscan; reflexivity).
  rewrite Hcur in H17. lia.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_4 : p067_fruit_distribution_return_wit_4.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  unfold problem_67_pre in H10.
  destruct H10 as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]].
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - rewrite <- H9. rewrite Zlength_correct, Nat2Z.id. reflexivity.
  }
  assert (Hcur: fruit_cur_prefix len l = -1)
    by (unfold fruit_cur_prefix; rewrite Hscan; reflexivity).
  rewrite Hcur in H17. lia.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_5 : p067_fruit_distribution_return_wit_5.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  match goal with
  | Hpre: problem_67_pre l total_pre |- _ =>
      unfold problem_67_pre in Hpre;
      destruct Hpre as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]]
  end.
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - match goal with
      | Hlen: Zlength _ = len |- _ =>
          rewrite <- Hlen; rewrite Zlength_correct, Nat2Z.id; reflexivity
      end.
  }
  assert (Hcur: fruit_cur_prefix len l = -1)
    by (unfold fruit_cur_prefix; rewrite Hscan; reflexivity).
  match goal with
  | HcurEq: cur = fruit_cur_prefix len l |- _ => rewrite Hcur in HcurEq; lia
  end.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_6 : p067_fruit_distribution_return_wit_6.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  match goal with
  | Hpre: problem_67_pre l total_pre |- _ =>
      unfold problem_67_pre in Hpre;
      destruct Hpre as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]]
  end.
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - match goal with
      | Hlen: Zlength _ = len |- _ =>
          rewrite <- Hlen; rewrite Zlength_correct, Nat2Z.id; reflexivity
      end.
  }
  assert (Hcur: fruit_cur_prefix len l = -1)
    by (unfold fruit_cur_prefix; rewrite Hscan; reflexivity).
  match goal with
  | HcurEq: cur = fruit_cur_prefix len l |- _ => rewrite Hcur in HcurEq; lia
  end.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_7 : p067_fruit_distribution_return_wit_7.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  match goal with
  | Hpre: problem_67_pre l total_pre |- _ =>
      unfold problem_67_pre in Hpre;
      destruct Hpre as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]]
  end.
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - match goal with
      | Hlen: Zlength _ = len |- _ =>
          rewrite <- Hlen; rewrite Zlength_correct, Nat2Z.id; reflexivity
      end.
  }
  assert (Hn1: fruit_num1_prefix len l = parse_digits s_apples)
    by (unfold fruit_num1_prefix; rewrite Hscan; reflexivity).
  assert (Hn2: fruit_num2_prefix len l = parse_digits s_oranges)
    by (unfold fruit_num2_prefix; rewrite Hscan; reflexivity).
  match goal with Hn1Eq: num1 = fruit_num1_prefix len l |- _ => rewrite Hn1 in Hn1Eq end.
  match goal with Hn2Eq: num2 = fruit_num2_prefix len l |- _ => rewrite Hn2 in Hn2Eq end.
  subst num1 num2.
  unfold problem_67_spec.
  entailer!.
  exists s_apples, s_oranges.
  split; [assumption|].
  split; [assumption|].
  split; [assumption|].
  split; [assumption|].
  split; [assumption|].
  reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_8 : p067_fruit_distribution_return_wit_8.
Proof.
  pre_process.
  assert (Hi: i = len) by lia; subst i.
  match goal with
  | Hpre: problem_67_pre l total_pre |- _ =>
      unfold problem_67_pre in Hpre;
      destruct Hpre as [_ [s_apples [s_oranges [Hane [Hone [Hap [Hor Hl]]]]]]]
  end.
  assert (Hparse_digits_nonneg:
    forall xs acc,
      0 <= acc ->
      all_digits_z xs ->
      0 <= parse_digits_z_aux xs acc).
  {
    induction xs as [|c xs IH]; intros acc Hacc Hdig; simpl.
    - lia.
    - apply IH.
      + assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        unfold digit_value. nia.
      + intros x Hinx. apply Hdig. simpl. auto.
  }
  assert (Hfruit_scan_problem_67:
    forall s_apples s_oranges,
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      fruit_state_after_nat
        (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
        (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
  {
    assert (Hfirstn_succ_nth_local:
      forall (A : Type) k (s : list A) d,
        (k < length s)%nat ->
        firstn (S k) s = firstn k s ++ nth k s d :: nil).
    {
      intros A k.
      revert A.
      induction k; intros A [|a s] d Hlt; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IHk. lia.
    }
    assert (Hfruit_state_after_nat_fold_left_aux:
      forall k s,
        (k <= length s)%nat ->
        fruit_state_after_nat k s =
          fold_left fruit_step (firstn k s) (-1, -1, -1)).
    {
      induction k; intros s Hle.
      - reflexivity.
      - simpl fruit_state_after_nat.
        rewrite IHk by lia.
        rewrite (Hfirstn_succ_nth_local Z k s 0%Z) by lia.
        rewrite fold_left_app. simpl.
        f_equal.
        unfold Znth. rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hfruit_state_after_nat_fold_left:
      forall s,
        fruit_state_after_nat (length s) s =
          fold_left fruit_step s (-1, -1, -1)).
    {
      intros s.
      rewrite Hfruit_state_after_nat_fold_left_aux by lia.
      rewrite firstn_all. reflexivity.
    }
    assert (Hfold_digits:
      forall xs n1 n2 cur0 acc,
        cur0 = acc ->
        0 <= acc ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, cur0) =
          (n1, n2, parse_digits_z_aux xs acc)).
    {
      induction xs as [|c xs IH]; intros n1 n2 cur0 acc Hcur0 Hacc Hdig.
      - subst. reflexivity.
      - subst cur0. simpl.
        unfold fruit_step, digit_value.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (Z.ltb acc 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite IH with (acc := acc * 10 + (c - 48)).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. nia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_digits_from_empty_cur:
      forall xs n1 n2,
        xs <> nil ->
        all_digits_z xs ->
        fold_left fruit_step xs (n1, n2, -1) =
          (n1, n2, parse_digits xs)).
    {
      intros xs n1 n2 Hne Hdig.
      unfold parse_digits.
      simpl.
      unfold fruit_step, digit_value.
      destruct xs as [|c xs].
      - contradiction.
      - simpl in Hdig.
        assert (Hc: 48 <= c <= 57).
        { apply Hdig. simpl. auto. }
        replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia).
        replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        replace (Z.ltb (-1) 0) with true by reflexivity.
        simpl.
        replace (andb (Z.leb 48 c) (Z.leb c 57)) with true
          by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
        simpl.
        change (fold_left fruit_step xs (n1, n2, digit_value c) =
                (n1, n2, parse_digits_z_aux xs (digit_value c))).
        rewrite Hfold_digits with (acc := digit_value c).
        + reflexivity.
        + reflexivity.
        + unfold digit_value. lia.
        + intros x Hinx. apply Hdig. simpl. auto.
    }
    assert (Hfold_apples_and:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= cur ->
        fold_left fruit_step fruit_apples_and st =
          (fruit_commit_num1 n1 cur, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hcur0.
      unfold fruit_apples_and.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
    }
    assert (Hfold_oranges:
      forall st,
        let '(n1,n2,cur) := st in
        0 <= n1 ->
        0 <= cur ->
        fold_left fruit_step fruit_oranges st =
          (n1, fruit_commit_num2 n1 n2 cur, -1)).
    {
      intros [[n1 n2] cur0] Hn1 Hcur0.
      unfold fruit_oranges.
      cbv [fold_left fruit_step digit_value].
      replace (Z.leb 0 cur0) with true by (symmetry; apply Z.leb_le; lia).
      unfold fruit_commit_num1.
      replace (Z.ltb n1 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    }
    intros xs ys Hxsne Hysne Hxs Hys.
    rewrite Hfruit_state_after_nat_fold_left.
    repeat rewrite fold_left_app.
    rewrite Hfold_digits_from_empty_cur by (try exact Hxsne; exact Hxs).
    unfold parse_digits.
    assert (Hxs_nonneg: 0 <= parse_digits_z_aux xs 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    pose proof (Hfold_apples_and (-1, -1, parse_digits_z_aux xs 0) Hxs_nonneg) as Hfa.
    rewrite Hfa.
    unfold fruit_commit_num1, fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    rewrite Hfold_digits_from_empty_cur by (try exact Hysne; exact Hys).
    assert (Hys_nonneg: 0 <= parse_digits_z_aux ys 0).
    { apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    unfold parse_digits.
    pose proof (Hfold_oranges (parse_digits_z_aux xs 0, -1, parse_digits_z_aux ys 0)
                Hxs_nonneg Hys_nonneg) as Hfo.
    rewrite Hfo.
    unfold fruit_commit_num2.
    replace (Z.ltb (parse_digits_z_aux xs 0) 0) with false.
    2:{ symmetry. apply Z.ltb_ge. apply Hparse_digits_nonneg; auto; lia. }
    replace (Z.ltb (-1) 0) with true by reflexivity.
    reflexivity.
  }
  assert (Hscan: fruit_state_after_nat (Z.to_nat len) l =
                 (parse_digits s_apples, parse_digits s_oranges, -1)).
  { subst l. replace (Z.to_nat len) with
      (length (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
    - apply Hfruit_scan_problem_67; auto.
    - match goal with
      | Hlen: Zlength _ = len |- _ =>
          rewrite <- Hlen; rewrite Zlength_correct, Nat2Z.id; reflexivity
      end.
  }
  assert (Hn1: fruit_num1_prefix len l = parse_digits s_apples)
    by (unfold fruit_num1_prefix; rewrite Hscan; reflexivity).
  match goal with
  | Hn1Eq: num1 = fruit_num1_prefix len l |- _ =>
      rewrite Hn1 in Hn1Eq; unfold parse_digits in Hn1Eq;
      pose proof (Hparse_digits_nonneg s_apples 0 ltac:(lia) Hap); lia
  end.
Qed.

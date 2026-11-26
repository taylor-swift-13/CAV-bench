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
From SimpleC.EE.CAV.verify_20260626_08533719151_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_57 : p067_fruit_distribution_safety_wit_57.
Proof.
  pre_process.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (&("slen") # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia | unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix; simpl; reflexivity].
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2 : p067_fruit_distribution_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    + rewrite app_Znth1 by lia. reflexivity.
    + rewrite app_Znth1 by lia. apply H5. lia.
    + rewrite app_Znth1 by lia. apply H5. lia.
    + intros [[Hdig_lo Hdig_hi] Hcur_nonneg].
      rewrite app_Znth1 in Hdig_lo by lia.
      rewrite app_Znth1 in Hdig_hi by lia.
      unfold fruit_state_safe in H6.
      destruct H6 as [_ Hdigit].
      specialize (Hdigit i ltac:(lia)).
      unfold fruit_digit_update_safe in Hdigit.
      specialize (Hdigit ltac:(unfold is_digit; lia)).
      rewrite <- H13 in Hdigit.
      unfold int_cur_mul10_bound in Hdigit.
      destruct Hdigit as [Hlt | [_ Hbound]]; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_1 : p067_fruit_distribution_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_2 : p067_fruit_distribution_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_3 : p067_fruit_distribution_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_4 : p067_fruit_distribution_entail_wit_3_4.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_5 : p067_fruit_distribution_entail_wit_3_5.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_6 : p067_fruit_distribution_entail_wit_3_6.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_7 : p067_fruit_distribution_entail_wit_3_7.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_8 : p067_fruit_distribution_entail_wit_3_8.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_9 : p067_fruit_distribution_entail_wit_3_9.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_10 : p067_fruit_distribution_entail_wit_3_10.
Proof.
  pre_process.
  assert (Hstate_i : fruit_state_after_nat (Z.to_nat i) l = (num1, num2, cur)).
  { destruct (fruit_state_after_nat (Z.to_nat i) l) as [[a b] c] eqn:Hst.
    match goal with Hn1 : num1 = fruit_num1_prefix i l |- _ => unfold fruit_num1_prefix in Hn1; rewrite Hst in Hn1 end.
    match goal with Hn2 : num2 = fruit_num2_prefix i l |- _ => unfold fruit_num2_prefix in Hn2; rewrite Hst in Hn2 end.
    match goal with Hc : cur = fruit_cur_prefix i l |- _ => unfold fruit_cur_prefix in Hc; rewrite Hst in Hc end.
    subst; reflexivity. }
  assert (Hstep : fruit_state_after_nat (Z.to_nat (i + 1)) l =
                  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0)).
  { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl. replace (Z.of_nat (Z.to_nat i)) with i by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: match goal with
    | |- _ = fruit_num1_prefix _ _ => unfold fruit_num1_prefix
    | |- _ = fruit_num2_prefix _ _ => unfold fruit_num2_prefix
    | |- _ = fruit_cur_prefix _ _ => unfold fruit_cur_prefix
    end;
    rewrite Hstep, Hstate_i;
    match goal with Hchr : ?c = Znth ?idx ?lst 0 |- _ => rewrite <- Hchr end;
    unfold fruit_step, fruit_commit_num1, fruit_commit_num2, digit_value;
    repeat match goal with
    | H : ?c < 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?c >= 48 |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : 48 <= ?c |- context[Z.leb 48 ?c] => replace (Z.leb 48 c) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c <= 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?c > 57 |- context[Z.leb ?c 57] => replace (Z.leb c 57) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_4 : p067_fruit_distribution_entail_wit_4.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (&("i") # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_5_1 : p067_fruit_distribution_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: unfold fruit_flush_num1, fruit_flush_num2, fruit_commit_num1, fruit_commit_num2;
    repeat match goal with
    | Hlen : Zlength ?lst = ?n |- context[Zlength ?lst] => rewrite Hlen
    | Hn1 : ?x = fruit_num1_prefix ?n ?lst |- context[fruit_num1_prefix ?n ?lst] => rewrite <- Hn1
    | Hn2 : ?x = fruit_num2_prefix ?n ?lst |- context[fruit_num2_prefix ?n ?lst] => rewrite <- Hn2
    | Hc : ?x = fruit_cur_prefix ?n ?lst |- context[fruit_cur_prefix ?n ?lst] => rewrite <- Hc
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_5_2 : p067_fruit_distribution_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: unfold fruit_flush_num1, fruit_flush_num2, fruit_commit_num1, fruit_commit_num2;
    repeat match goal with
    | Hlen : Zlength ?lst = ?n |- context[Zlength ?lst] => rewrite Hlen
    | Hn1 : ?x = fruit_num1_prefix ?n ?lst |- context[fruit_num1_prefix ?n ?lst] => rewrite <- Hn1
    | Hn2 : ?x = fruit_num2_prefix ?n ?lst |- context[fruit_num2_prefix ?n ?lst] => rewrite <- Hn2
    | Hc : ?x = fruit_cur_prefix ?n ?lst |- context[fruit_cur_prefix ?n ?lst] => rewrite <- Hc
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_5_3 : p067_fruit_distribution_entail_wit_5_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: unfold fruit_flush_num1, fruit_flush_num2, fruit_commit_num1, fruit_commit_num2;
    repeat match goal with
    | Hlen : Zlength ?lst = ?n |- context[Zlength ?lst] => rewrite Hlen
    | Hn1 : ?x = fruit_num1_prefix ?n ?lst |- context[fruit_num1_prefix ?n ?lst] => rewrite <- Hn1
    | Hn2 : ?x = fruit_num2_prefix ?n ?lst |- context[fruit_num2_prefix ?n ?lst] => rewrite <- Hn2
    | Hc : ?x = fruit_cur_prefix ?n ?lst |- context[fruit_cur_prefix ?n ?lst] => rewrite <- Hc
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_5_4 : p067_fruit_distribution_entail_wit_5_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: unfold fruit_flush_num1, fruit_flush_num2, fruit_commit_num1, fruit_commit_num2;
    repeat match goal with
    | Hlen : Zlength ?lst = ?n |- context[Zlength ?lst] => rewrite Hlen
    | Hn1 : ?x = fruit_num1_prefix ?n ?lst |- context[fruit_num1_prefix ?n ?lst] => rewrite <- Hn1
    | Hn2 : ?x = fruit_num2_prefix ?n ?lst |- context[fruit_num2_prefix ?n ?lst] => rewrite <- Hn2
    | Hc : ?x = fruit_cur_prefix ?n ?lst |- context[fruit_cur_prefix ?n ?lst] => rewrite <- Hc
    | H : ?x >= 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : 0 <= ?x |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with true by (symmetry; apply Z.leb_le; lia)
    | H : ?x < 0 |- context[Z.leb 0 ?x] => replace (Z.leb 0 x) with false by (symmetry; apply Z.leb_gt; lia)
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_1 : p067_fruit_distribution_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: unfold fruit_final_num1, fruit_final_num2;
    repeat match goal with
    | Hf1 : ?x = fruit_flush_num1 ?lst |- context[fruit_flush_num1 ?lst] => rewrite <- Hf1
    | Hf2 : ?x = fruit_flush_num2 ?lst |- context[fruit_flush_num2 ?lst] => rewrite <- Hf2
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_2 : p067_fruit_distribution_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    all: unfold fruit_final_num1, fruit_final_num2;
    repeat match goal with
    | Hf1 : ?x = fruit_flush_num1 ?lst |- context[fruit_flush_num1 ?lst] => rewrite <- Hf1
    | Hf2 : ?x = fruit_flush_num2 ?lst |- context[fruit_flush_num2 ?lst] => rewrite <- Hf2
    | H : ?x >= 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : 0 <= ?x |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with false by (symmetry; apply Z.ltb_ge; lia)
    | H : ?x < 0 |- context[Z.ltb ?x 0] => replace (Z.ltb x 0) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    simpl; lia || reflexivity.
Qed.
Lemma proof_of_p067_fruit_distribution_entail_wit_7_2 : p067_fruit_distribution_entail_wit_7_2.
Proof.
  pre_process.
  assert (Hstate_fold_prefix :
    forall (prefix suffix : list Z),
      fruit_state_after_nat (Datatypes.length prefix) (prefix ++ suffix) =
      fold_left fruit_step prefix (-1, -1, -1)).
  {
    intros prefix.
    induction prefix as [| a prefix IH] using rev_ind; intros suffix.
    - reflexivity.
    - rewrite length_app.
      simpl.
      replace (Datatypes.length prefix + 1)%nat with (S (Datatypes.length prefix)) by lia.
      simpl.
      replace ((prefix ++ a :: nil) ++ suffix) with (prefix ++ a :: suffix)
        by (rewrite <- app_assoc; reflexivity).
      rewrite IH.
      assert (HZnth: Znth (Z.of_nat (Datatypes.length prefix)) (prefix ++ a :: suffix) 0 = a).
      {
        rewrite app_Znth2.
        - replace (Z.of_nat (Datatypes.length prefix) - Zlength prefix) with 0
            by (rewrite Zlength_correct; lia).
          rewrite Znth0_cons.
          reflexivity.
        - rewrite Zlength_correct.
          lia.
      }
      rewrite HZnth.
      rewrite fold_left_app.
      simpl.
      reflexivity.
  }
  assert (Hparse_aux_nonneg :
    forall (ds : list Z) (acc : Z),
      all_digits_z ds -> 0 <= acc -> 0 <= parse_digits_z_aux ds acc).
  {
    induction ds as [| c rest IH]; intros acc Hall Hacc.
    - simpl. lia.
    - simpl.
      assert (Hc: is_digit c).
      { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
      apply IH.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + unfold is_digit, digit_value in *.
        lia.
  }
  assert (Hparse_nonneg :
    forall (ds : list Z), ds <> nil -> all_digits_z ds -> 0 <= parse_digits ds).
  {
    intros ds Hne Hall.
    destruct ds as [| c rest].
    - contradiction.
    - unfold parse_digits.
      simpl.
      apply Hparse_aux_nonneg.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + assert (Hc: is_digit c).
        { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
        unfold is_digit, digit_value in *.
        lia.
  }
  assert (Hdigits_acc :
    forall (ds : list Z) (n1 n2 acc : Z),
      all_digits_z ds ->
      0 <= acc ->
      fold_left fruit_step ds (n1, n2, acc) =
      (n1, n2, parse_digits_z_aux ds acc)).
  {
    induction ds as [| c rest IH]; intros n1 n2 acc Hall Hacc.
    - reflexivity.
    - simpl.
      assert (Hc: is_digit c).
      { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
      unfold fruit_step.
      unfold is_digit in Hc.
      destruct (Z.leb_spec0 48 c); [| lia].
      destruct (Z.leb_spec0 c 57); [| lia].
      simpl.
      destruct (Z.ltb_spec0 acc 0); [lia |].
      simpl.
      apply IH.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + unfold digit_value in *.
        lia.
  }
  assert (Hdigits_run :
    forall (ds : list Z) (n1 n2 : Z),
      ds <> nil ->
      all_digits_z ds ->
      fold_left fruit_step ds (n1, n2, -1) = (n1, n2, parse_digits ds)).
  {
    intros ds n1 n2 Hne Hall.
    destruct ds as [| c rest].
    - contradiction.
    - simpl.
      assert (Hc: is_digit c).
      { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
      unfold fruit_step.
      unfold is_digit in Hc.
      destruct (Z.leb_spec0 48 c); [| lia].
      destruct (Z.leb_spec0 c 57); [| lia].
      simpl.
      destruct (Z.ltb_spec0 (-1) 0); [| lia].
      simpl.
      replace (0 * 10 + digit_value c) with (digit_value c) by lia.
      unfold parse_digits.
      simpl.
      apply Hdigits_acc.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + unfold digit_value in *.
        lia.
  }
  assert (Hfold_apples_and :
    forall n : Z,
      0 <= n ->
      fold_left fruit_step fruit_apples_and (-1, -1, n) = (n, -1, -1)).
  {
    intros n Hn.
    cbv [fruit_apples_and fold_left fruit_step fruit_commit_num1
      fruit_commit_num2 digit_value].
    destruct (Z.leb_spec0 0 n); [| lia].
    destruct (Z.ltb_spec0 (-1) 0); [| lia].
    reflexivity.
  }
  assert (Hfold_oranges :
    forall n1 n2 : Z,
      0 <= n1 ->
      0 <= n2 ->
      fold_left fruit_step fruit_oranges (n1, -1, n2) = (n1, n2, -1)).
  {
    intros n1 n2 Hn1 Hn2.
    cbv [fruit_oranges fold_left fruit_step fruit_commit_num1
      fruit_commit_num2 digit_value].
    destruct (Z.leb_spec0 0 n2); [| lia].
    destruct (Z.ltb_spec0 n1 0); [lia |].
    destruct (Z.ltb_spec0 (-1) 0); [| lia].
    reflexivity.
  }
  assert (Hscanner :
    forall (s_apples s_oranges : list Z),
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      let s := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
      fruit_flush_num1 s = parse_digits s_apples /\
      fruit_flush_num2 s = parse_digits s_oranges /\
      fruit_final_num1 s = parse_digits s_apples /\
      fruit_final_num2 s = parse_digits s_oranges).
  {
    intros s_apples s_oranges Hap_ne Hor_ne Hap_digits Hor_digits.
    set (s := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges).
    assert (Hap_nonneg: 0 <= parse_digits s_apples)
      by (apply Hparse_nonneg; assumption).
    assert (Hor_nonneg: 0 <= parse_digits s_oranges)
      by (apply Hparse_nonneg; assumption).
    assert (Hstate:
      fruit_state_after_nat (Z.to_nat (Zlength s)) s =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
    {
      unfold s.
      set (whole := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges).
      rewrite Zlength_correct, Nat2Z.id.
      change (fruit_state_after_nat (Datatypes.length whole) whole =
        (parse_digits s_apples, parse_digits s_oranges, -1)).
      replace (fruit_state_after_nat (Datatypes.length whole) whole)
        with (fruit_state_after_nat (Datatypes.length whole) (whole ++ nil))
        by (rewrite app_nil_r; reflexivity).
      rewrite Hstate_fold_prefix.
      subst whole.
      repeat rewrite fold_left_app.
      rewrite (Hdigits_run s_apples (-1) (-1) Hap_ne Hap_digits).
      rewrite (Hfold_apples_and (parse_digits s_apples) Hap_nonneg).
      rewrite (Hdigits_run s_oranges (parse_digits s_apples) (-1) Hor_ne Hor_digits).
      rewrite (Hfold_oranges (parse_digits s_apples) (parse_digits s_oranges)
                 Hap_nonneg Hor_nonneg).
      reflexivity.
    }
    unfold fruit_final_num1, fruit_final_num2.
    unfold fruit_flush_num1, fruit_flush_num2,
      fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix.
    fold s.
    rewrite Hstate.
    unfold fruit_commit_num1, fruit_commit_num2.
    destruct (Z.leb_spec0 0 (-1)); [lia | simpl].
    destruct (Z.ltb_spec0 (parse_digits s_apples) 0); [lia | simpl].
    destruct (Z.ltb_spec0 (parse_digits s_oranges) 0); [lia | simpl].
    repeat split; reflexivity.
  }
  unfold problem_67_pre in H4.
  destruct H4 as
    [_ [s_apples [s_oranges
      [Hap_ne [Hor_ne [Hap_digits [Hor_digits Hl]]]]]]].
  subst l.
  pose proof (Hscanner s_apples s_oranges Hap_ne Hor_ne Hap_digits Hor_digits)
    as (Hflush1 & Hflush2 & Hfinal1 & Hfinal2).
  assert (Hnum2_final: num2 = fruit_final_num2 (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges)).
  {
    unfold fruit_final_num2.
    rewrite <- H10.
    destruct (Z.ltb_spec0 num2 0); [lia |].
    reflexivity.
  }
  assert (Hnum1_parse: num1 = parse_digits s_apples).
  { rewrite H9. exact Hfinal1. }
  assert (Hnum2_parse: num2 = parse_digits s_oranges).
  { rewrite Hnum2_final. exact Hfinal2. }
  assert (Houtput_eq:
    fruit_output (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) total_pre =
    total_pre - num1 - num2).
  {
    unfold fruit_output.
    rewrite <- H9.
    rewrite <- Hnum2_final.
    lia.
  }
  unfold fruit_output_safe in H7.
  destruct H7 as [Hsafe1 Hsafe2].
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1)
      ((s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try eassumption.
    + unfold problem_67_pre.
      split.
      * exact H2.
      * exists s_apples, s_oranges.
        split; [exact Hap_ne |].
        split; [exact Hor_ne |].
        split; [exact Hap_digits |].
        split; [exact Hor_digits |].
        reflexivity.
    + unfold fruit_output_safe.
      split.
      * exact Hsafe1.
      * exact Hsafe2.
    + unfold problem_67_spec.
      exists s_apples, s_oranges.
      split; [exact Hap_ne |].
      split; [exact Hor_ne |].
      split; [exact Hap_digits |].
      split; [exact Hor_digits |].
      split; [reflexivity |].
      rewrite Hnum1_parse.
      rewrite Hnum2_parse.
      lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_7_1 : p067_fruit_distribution_entail_wit_7_1.
Proof.
  pre_process.
  assert (Hstate_fold_prefix :
    forall (prefix suffix : list Z),
      fruit_state_after_nat (Datatypes.length prefix) (prefix ++ suffix) =
      fold_left fruit_step prefix (-1, -1, -1)).
  {
    intros prefix.
    induction prefix as [| a prefix IH] using rev_ind; intros suffix.
    - reflexivity.
    - rewrite length_app.
      simpl.
      replace (Datatypes.length prefix + 1)%nat with (S (Datatypes.length prefix)) by lia.
      simpl.
      replace ((prefix ++ a :: nil) ++ suffix) with (prefix ++ a :: suffix)
        by (rewrite <- app_assoc; reflexivity).
      rewrite IH.
      assert (HZnth: Znth (Z.of_nat (Datatypes.length prefix)) (prefix ++ a :: suffix) 0 = a).
      {
        rewrite app_Znth2.
        - replace (Z.of_nat (Datatypes.length prefix) - Zlength prefix) with 0
            by (rewrite Zlength_correct; lia).
          rewrite Znth0_cons.
          reflexivity.
        - rewrite Zlength_correct.
          lia.
      }
      rewrite HZnth.
      rewrite fold_left_app.
      simpl.
      reflexivity.
  }
  assert (Hparse_aux_nonneg :
    forall (ds : list Z) (acc : Z),
      all_digits_z ds -> 0 <= acc -> 0 <= parse_digits_z_aux ds acc).
  {
    induction ds as [| c rest IH]; intros acc Hall Hacc.
    - simpl. lia.
    - simpl.
      assert (Hc: is_digit c).
      { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
      apply IH.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + unfold is_digit, digit_value in *.
        lia.
  }
  assert (Hparse_nonneg :
    forall (ds : list Z), ds <> nil -> all_digits_z ds -> 0 <= parse_digits ds).
  {
    intros ds Hne Hall.
    destruct ds as [| c rest].
    - contradiction.
    - unfold parse_digits.
      simpl.
      apply Hparse_aux_nonneg.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + assert (Hc: is_digit c).
        { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
        unfold is_digit, digit_value in *.
        lia.
  }
  assert (Hdigits_acc :
    forall (ds : list Z) (n1 n2 acc : Z),
      all_digits_z ds ->
      0 <= acc ->
      fold_left fruit_step ds (n1, n2, acc) =
      (n1, n2, parse_digits_z_aux ds acc)).
  {
    induction ds as [| c rest IH]; intros n1 n2 acc Hall Hacc.
    - reflexivity.
    - simpl.
      assert (Hc: is_digit c).
      { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
      unfold fruit_step.
      unfold is_digit in Hc.
      destruct (Z.leb_spec0 48 c); [| lia].
      destruct (Z.leb_spec0 c 57); [| lia].
      simpl.
      destruct (Z.ltb_spec0 acc 0); [lia |].
      simpl.
      apply IH.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + unfold digit_value in *.
        lia.
  }
  assert (Hdigits_run :
    forall (ds : list Z) (n1 n2 : Z),
      ds <> nil ->
      all_digits_z ds ->
      fold_left fruit_step ds (n1, n2, -1) = (n1, n2, parse_digits ds)).
  {
    intros ds n1 n2 Hne Hall.
    destruct ds as [| c rest].
    - contradiction.
    - simpl.
      assert (Hc: is_digit c).
      { unfold all_digits_z in Hall. apply Hall. left. reflexivity. }
      unfold fruit_step.
      unfold is_digit in Hc.
      destruct (Z.leb_spec0 48 c); [| lia].
      destruct (Z.leb_spec0 c 57); [| lia].
      simpl.
      destruct (Z.ltb_spec0 (-1) 0); [| lia].
      simpl.
      replace (0 * 10 + digit_value c) with (digit_value c) by lia.
      unfold parse_digits.
      simpl.
      apply Hdigits_acc.
      + unfold all_digits_z in *.
        intros d Hd.
        apply Hall.
        right.
        exact Hd.
      + unfold digit_value in *.
        lia.
  }
  assert (Hfold_apples_and :
    forall n : Z,
      0 <= n ->
      fold_left fruit_step fruit_apples_and (-1, -1, n) = (n, -1, -1)).
  {
    intros n Hn.
    cbv [fruit_apples_and fold_left fruit_step fruit_commit_num1
      fruit_commit_num2 digit_value].
    destruct (Z.leb_spec0 0 n); [| lia].
    destruct (Z.ltb_spec0 (-1) 0); [| lia].
    reflexivity.
  }
  assert (Hfold_oranges :
    forall n1 n2 : Z,
      0 <= n1 ->
      0 <= n2 ->
      fold_left fruit_step fruit_oranges (n1, -1, n2) = (n1, n2, -1)).
  {
    intros n1 n2 Hn1 Hn2.
    cbv [fruit_oranges fold_left fruit_step fruit_commit_num1
      fruit_commit_num2 digit_value].
    destruct (Z.leb_spec0 0 n2); [| lia].
    destruct (Z.ltb_spec0 n1 0); [lia |].
    destruct (Z.ltb_spec0 (-1) 0); [| lia].
    reflexivity.
  }
  assert (Hscanner :
    forall (s_apples s_oranges : list Z),
      s_apples <> nil ->
      s_oranges <> nil ->
      all_digits_z s_apples ->
      all_digits_z s_oranges ->
      let s := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
      fruit_flush_num1 s = parse_digits s_apples /\
      fruit_flush_num2 s = parse_digits s_oranges /\
      fruit_final_num1 s = parse_digits s_apples /\
      fruit_final_num2 s = parse_digits s_oranges).
  {
    intros s_apples s_oranges Hap_ne Hor_ne Hap_digits Hor_digits.
    set (s := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges).
    assert (Hap_nonneg: 0 <= parse_digits s_apples)
      by (apply Hparse_nonneg; assumption).
    assert (Hor_nonneg: 0 <= parse_digits s_oranges)
      by (apply Hparse_nonneg; assumption).
    assert (Hstate:
      fruit_state_after_nat (Z.to_nat (Zlength s)) s =
      (parse_digits s_apples, parse_digits s_oranges, -1)).
    {
      unfold s.
      set (whole := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges).
      rewrite Zlength_correct, Nat2Z.id.
      change (fruit_state_after_nat (Datatypes.length whole) whole =
        (parse_digits s_apples, parse_digits s_oranges, -1)).
      replace (fruit_state_after_nat (Datatypes.length whole) whole)
        with (fruit_state_after_nat (Datatypes.length whole) (whole ++ nil))
        by (rewrite app_nil_r; reflexivity).
      rewrite Hstate_fold_prefix.
      subst whole.
      repeat rewrite fold_left_app.
      rewrite (Hdigits_run s_apples (-1) (-1) Hap_ne Hap_digits).
      rewrite (Hfold_apples_and (parse_digits s_apples) Hap_nonneg).
      rewrite (Hdigits_run s_oranges (parse_digits s_apples) (-1) Hor_ne Hor_digits).
      rewrite (Hfold_oranges (parse_digits s_apples) (parse_digits s_oranges)
                 Hap_nonneg Hor_nonneg).
      reflexivity.
    }
    unfold fruit_final_num1, fruit_final_num2.
    unfold fruit_flush_num1, fruit_flush_num2,
      fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix.
    fold s.
    rewrite Hstate.
    unfold fruit_commit_num1, fruit_commit_num2.
    destruct (Z.leb_spec0 0 (-1)); [lia | simpl].
    destruct (Z.ltb_spec0 (parse_digits s_apples) 0); [lia | simpl].
    destruct (Z.ltb_spec0 (parse_digits s_oranges) 0); [lia | simpl].
    repeat split; reflexivity.
  }
  unfold problem_67_pre in H4.
  destruct H4 as
    [_ [s_apples [s_oranges
      [Hap_ne [Hor_ne [Hap_digits [Hor_digits Hl]]]]]]].
  subst l.
  pose proof (Hscanner s_apples s_oranges Hap_ne Hor_ne Hap_digits Hor_digits)
    as (_ & Hflush2 & _ & _).
  assert (Hor_nonneg: 0 <= parse_digits s_oranges)
    by (apply Hparse_nonneg; assumption).
  assert (Hcontra: False).
  {
    rewrite Hflush2 in H10.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1)
      ((s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges) ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; contradiction.
Qed.

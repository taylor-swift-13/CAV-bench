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
From SimpleC.EE.CAV.verify_20260720_16592518127_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Proof.
  intros brackets_pre len l level i.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : paren_level_upto i l <= i).
    { assert (Hle : forall n, paren_level_upto_nat n l <= Z.of_nat n).
      { intro n. induction n as [| n' IH].
        - simpl. lia.
        - simpl.
          assert (Hd : paren_delta (Znth (Z.of_nat n') l 0) <= 1).
          { unfold paren_delta.
            destruct (Z.eqb (Znth (Z.of_nat n') l 0) 40); destruct (Z.eqb (Znth (Z.of_nat n') l 0) 41); lia. }
          lia. }
      unfold paren_level_upto.
      pose proof (Hle (Z.to_nat i)) as Hle2.
      rewrite Z2Nat.id in Hle2 by lia.
      exact Hle2. }
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  intros brackets_pre len l retval.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: first [ lia | assumption
      | (unfold paren_level_upto; cbn; lia)
      | (unfold paren_nonnegative_prefix; intros k [Hk1 Hk2]; lia) ].
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  intros brackets_pre len l level i.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  all: try (dump_pre_spatial; unfold paren_nonnegative_prefix; intros k [Hk1 Hk2]; lia).
  apply derivable1s_coq_prop_r.
  pose proof (app_Znth1 0 l (cons 0 nil) i) as Happ.
  assert (Hpre : 0 <= i < Zlength l) by (split; [ assumption | lia ]).
  rewrite (Happ Hpre) in H.
  assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0));
    [ unfold paren_level_upto;
      rewrite Z2Nat.inj_add by lia;
      replace (Z.to_nat 1) with 1%nat by reflexivity;
      replace (Z.to_nat i + 1%nat)%nat with (S (Z.to_nat i)) by lia;
      simpl;
      rewrite (Z2Nat.id i) by lia;
      reflexivity | ].
  unfold paren_delta in Hstep.
  rewrite H in Hstep.
  simpl in Hstep.
  lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  intros brackets_pre len l level i.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  all: try (dump_pre_spatial; unfold paren_nonnegative_prefix; intros k [Hk1 Hk2]; lia).
  apply derivable1s_coq_prop_r.
  pose proof (app_Znth1 0 l (cons 0 nil) i) as Happ.
  assert (Hpre : 0 <= i < Zlength l) by (split; [ assumption | lia ]).
  rewrite (Happ Hpre) in H.
  assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0));
    [ unfold paren_level_upto;
      rewrite Z2Nat.inj_add by lia;
      replace (Z.to_nat 1) with 1%nat by reflexivity;
      replace (Z.to_nat i + 1%nat)%nat with (S (Z.to_nat i)) by lia;
      simpl;
      rewrite (Z2Nat.id i) by lia;
      reflexivity | ].
  unfold paren_delta in Hstep.
  rewrite H in Hstep.
  simpl in Hstep.
  lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  intros brackets_pre len l level i.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  all: try (dump_pre_spatial; unfold paren_nonnegative_prefix; intros k [Hk1 Hk2]; lia).
  apply derivable1s_coq_prop_r.
  pose proof (app_Znth1 0 l (cons 0 nil) i) as Happ.
  assert (Hpre : 0 <= i < Zlength l) by (split; [ assumption | lia ]).
  rewrite (Happ Hpre) in H.
  rewrite (Happ Hpre) in H0.
  assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0));
    [ unfold paren_level_upto;
      rewrite Z2Nat.inj_add by lia;
      replace (Z.to_nat 1) with 1%nat by reflexivity;
      replace (Z.to_nat i + 1%nat)%nat with (S (Z.to_nat i)) by lia;
      simpl;
      rewrite (Z2Nat.id i) by lia;
      reflexivity | ].
  unfold paren_delta in Hstep.
  destruct (Z.eqb (Znth i l 0) 40) eqn: E1.
  - apply Z.eqb_eq in E1. contradiction.
  - destruct (Z.eqb (Znth i l 0) 41) eqn: E2.
    + apply Z.eqb_eq in E2. contradiction.
    + simpl in Hstep. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_3 : p061_correct_bracketing_entail_wit_3.
Proof.
  intros brackets_pre len l i level.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  all: try (dump_pre_spatial; unfold paren_nonnegative_prefix; intros k [Hk1 Hk2]; lia).
  apply derivable1s_coq_prop_r.
  unfold paren_nonnegative_prefix.
  intros k [Hk1 Hk2].
  destruct (Z_lt_le_dec k i) as [Hklti | Hkeqi].
  - assert (Hprefix : paren_nonnegative_prefix i l) by assumption.
    apply Hprefix. split; [assumption | assumption].
  - assert (k = i) by lia. subst k.
    assert (Heq : level = paren_level_upto (i + 1) l) by assumption.
    assert (Hge : level >= 0) by assumption.
    rewrite Heq in Hge.
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  intros brackets_pre len l level i.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  apply derivable1s_coq_prop_r.
  unfold problem_61_spec, bool_of, paren_balanced.
  assert (Hbf : Z.eqb 1 1 = true) by reflexivity.
  rewrite Hbf.
  assert (Hi : i = Zlength l) by lia.
  assert (Hlv0 : level = 0) by assumption.
  assert (Hlvi : level = paren_level_upto i l) by assumption.
  assert (Hnp : paren_nonnegative_prefix i l) by assumption.
  assert (Hlv : paren_level_upto (Zlength l) l = 0).
  { rewrite <- Hi. rewrite <- Hlvi. exact Hlv0. }
  assert (Hnp' : paren_nonnegative_prefix (Zlength l) l).
  { rewrite <- Hi. exact Hnp. }
  tauto.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  intros brackets_pre len l level i.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  apply derivable1s_coq_prop_r.
  unfold problem_61_spec, bool_of, paren_balanced.
  assert (Hbf : Z.eqb 0 1 = false) by reflexivity.
  rewrite Hbf.
  assert (Hi : i = Zlength l) by lia.
  assert (Hne0 : level <> 0) by assumption.
  assert (Hlvi : level = paren_level_upto i l) by assumption.
  assert (Hnbal : ~ (paren_level_upto (Zlength l) l = 0 /\ paren_nonnegative_prefix (Zlength l) l)).
  { intros [Hlv _].
    rewrite <- Hi in Hlv.
    rewrite <- Hlvi in Hlv.
    apply Hne0. exact Hlv. }
  split.
  - intros Hfalse. discriminate Hfalse.
  - intros HP. exfalso. apply Hnbal. exact HP.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  intros brackets_pre len l i level.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
  apply derivable1s_coq_prop_r.
  unfold problem_61_spec, bool_of, paren_balanced.
  assert (Hbf : Z.eqb 0 1 = false) by reflexivity.
  rewrite Hbf.
  assert (Heq : level = paren_level_upto (i + 1) l) by assumption.
  assert (Hlt0 : level < 0) by assumption.
  assert (Hnbal : ~ (paren_level_upto (Zlength l) l = 0 /\ paren_nonnegative_prefix (Zlength l) l)).
  { intros [Hlv Hnp].
    assert (Hex : exists k, 0 <= k < Zlength l /\ paren_level_upto (k + 1) l < 0).
    { exists i. split.
      - split; [ assumption | lia ].
      - rewrite <- Heq. exact Hlt0. }
    unfold paren_nonnegative_prefix in Hnp.
    destruct Hex as [k [Hk1 Hk2]].
    pose proof (Hnp k Hk1) as Hk2pos.
    lia. }
  split.
  - intros Hfalse. discriminate Hfalse.
  - intros HP. exfalso. apply Hnbal. exact HP.
Qed.

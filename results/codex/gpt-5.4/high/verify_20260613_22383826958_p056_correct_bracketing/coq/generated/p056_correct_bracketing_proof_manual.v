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
From SimpleC.EE.CAV.verify_20260613_22383826958_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p056_correct_bracketing.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n")) # Int |-> len)).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption; try reflexivity.
    unfold angle_nonnegative_prefix; lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2 : p056_correct_bracketing_entail_wit_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 62 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption;
      try match goal with
          | Hlvl : ?lvl = angle_level_upto ?ii ?ll,
            Hchr : Znth ?ii ?ll 0 = 62 |- _ =>
              rewrite Hlvl;
              unfold angle_level_upto;
              replace (Z.to_nat (ii + 1)) with (S (Z.to_nat ii)) by lia;
              simpl;
              replace (Z.of_nat (Z.to_nat ii)) with ii by lia;
              rewrite Hchr;
              reflexivity
          end.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3_1 : p056_correct_bracketing_entail_wit_3_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hn60 : Znth i (app l (cons 0 nil)) 0 <> 60 |- _ =>
      rewrite app_Znth1 in Hn60 by (rewrite Hlen; lia)
  end.
  match goal with
  | Hn62 : Znth i (app l (cons 0 nil)) 0 <> 62 |- _ =>
      rewrite app_Znth1 in Hn62 by (rewrite Hlen; lia)
  end.
  match goal with Hpre : problem_56_pre l |- _ => pose proof Hpre as Hpre0 end.
  match goal with Hn60 : Znth i l 0 <> 60 |- _ => pose proof Hn60 as Hn600 end.
  match goal with Hn62 : Znth i l 0 <> 62 |- _ => pose proof Hn62 as Hn620 end.
  unfold problem_56_pre in Hpre0.
  rewrite Forall_forall in Hpre0.
  assert (Hin : In (Znth i l 0) l).
  { unfold Znth. apply nth_In.
    assert (Hi : 0 <= i < Zlength l) by (rewrite Hlen; lia).
    rewrite Zlength_correct in Hi. lia. }
  specialize (Hpre0 _ Hin).
  destruct Hpre0 as [Heq | Heq].
  - exfalso. apply Hn600. exact Heq.
  - exfalso. apply Hn620. exact Heq.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3_2 : p056_correct_bracketing_entail_wit_3_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 62 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption;
      try match goal with
          | Hlvl : ?lvl = angle_level_upto ?ii ?ll,
            Hchr : Znth ?ii ?ll 0 = 62 |- _ =>
              rewrite Hlvl;
              unfold angle_level_upto;
              replace (Z.to_nat (ii + 1)) with (S (Z.to_nat ii)) by lia;
              simpl;
              replace (Z.of_nat (Z.to_nat ii)) with ii by lia;
              rewrite Hchr;
              reflexivity
          end.
    unfold angle_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + apply H14. lia.
    + assert (k = i) by lia. subst k.
      unfold angle_level_upto in H13 |- *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite H0.
      cbn.
      rewrite <- H13.
      lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3_3 : p056_correct_bracketing_entail_wit_3_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 60 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption;
      try match goal with
          | Hlvl : ?lvl = angle_level_upto ?ii ?ll,
            Hchr : Znth ?ii ?ll 0 = 60 |- _ =>
              rewrite Hlvl;
              unfold angle_level_upto;
              replace (Z.to_nat (ii + 1)) with (S (Z.to_nat ii)) by lia;
              simpl;
              replace (Z.of_nat (Z.to_nat ii)) with ii by lia;
              rewrite Hchr;
              reflexivity
          end.
    unfold angle_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + apply H13. lia.
    + assert (k = i) by lia. subst k.
      unfold angle_level_upto in H12 |- *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite H0.
      cbn.
      rewrite <- H12.
      lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_4 : p056_correct_bracketing_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption;
      try rewrite Hi; try assumption.
    rewrite <- Hi. exact H10.
    rewrite <- Hi. exact H11.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_6 : p056_correct_bracketing_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    unfold problem_56_spec, angle_balanced, bool_of.
    split.
    + intros _. split; rewrite H2; assumption.
    + intros _. reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    unfold problem_56_spec, angle_balanced, bool_of.
    split.
    + discriminate.
    + intros [Hbal _].
      rewrite H2 in Hbal.
      rewrite <- H8 in Hbal.
      contradiction.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption.
    unfold problem_56_spec, angle_balanced, bool_of.
    split.
    + discriminate.
    + intros [_ Hprefix].
      unfold angle_nonnegative_prefix in Hprefix.
      rewrite H3 in Hprefix.
      specialize (Hprefix i).
      assert (0 <= i < len) by lia.
      specialize (Hprefix H10).
      rewrite <- H7 in Hprefix.
      lia.
Qed.

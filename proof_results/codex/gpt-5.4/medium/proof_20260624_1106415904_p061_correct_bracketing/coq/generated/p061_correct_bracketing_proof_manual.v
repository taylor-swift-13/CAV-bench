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
From SimpleC.EE.CAV.proof_20260624_1106415904_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold paren_level_upto.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix.
      intros k Hk.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcontra : False).
  {
    assert (Hnth : nth_error l (Z.to_nat i) = Some (Znth i l 0)).
    {
      unfold Znth.
      apply nth_error_nth'.
      match goal with
      | Hz : Zlength l = len |- _ =>
          rewrite Zlength_correct in Hz;
          lia
      end.
    }
    assert (Hin : In (Znth i l 0) l).
    { apply nth_error_In in Hnth. exact Hnth. }
    match goal with
    | Hpre : problem_61_pre l |- _ =>
        unfold problem_61_pre in Hpre;
        rewrite Forall_forall in Hpre;
        specialize (Hpre _ Hin)
    end.
    assert (Hsame : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    {
      unfold Znth.
      rewrite app_nth1.
      - reflexivity.
      - match goal with
        | Hz : Zlength l = len |- _ =>
            rewrite Zlength_correct in Hz;
            lia
        end.
    }
    match goal with
    | Hpre : Znth i l 0 = 40 \/ Znth i l 0 = 41 |- _ =>
        rewrite <- Hsame in Hpre;
        destruct Hpre as [H40 | H41];
        contradiction
    end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - contradiction.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hsame : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  {
    unfold Znth.
    rewrite app_nth1.
    - reflexivity.
    - match goal with
      | Hz : Zlength l = len |- _ =>
          rewrite Zlength_correct in Hz;
          lia
      end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hchar : Znth i l 0 = 41) by (rewrite <- Hsame; exact H0).
      match goal with
      | Hlvl : level = paren_level_upto i l |- _ => rewrite Hlvl
      | Hlvl : paren_level_upto i l = level |- _ => rewrite <- Hlvl
      end.
      unfold paren_level_upto.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      unfold paren_delta.
      rewrite Hchar.
      simpl.
      lia.
    + dump_pre_spatial.
      assert (Hchar : Znth i l 0 = 41) by (rewrite <- Hsame; exact H0).
      unfold paren_nonnegative_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * match goal with
        | Hpref : paren_nonnegative_prefix i l |- _ =>
            apply Hpref;
            lia
        end.
      * assert (k = i) by lia.
        subst k.
        assert (Hstep : paren_level_upto (i + 1) l = level - 1).
        {
          match goal with
          | Hlvl : level = paren_level_upto i l |- _ => rewrite Hlvl
          | Hlvl : paren_level_upto i l = level |- _ => rewrite <- Hlvl
          end.
          unfold paren_level_upto.
          rewrite Z2Nat.inj_add by lia.
          replace (Z.to_nat 1) with 1%nat by reflexivity.
          replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
          simpl.
          replace (Z.of_nat (Z.to_nat i)) with i by lia.
          unfold paren_delta.
          rewrite Hchar.
          simpl.
          lia.
        }
        rewrite Hstep.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hsame : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  {
    unfold Znth.
    rewrite app_nth1.
    - reflexivity.
    - match goal with
      | Hz : Zlength l = len |- _ =>
          rewrite Zlength_correct in Hz;
          lia
      end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hchar : Znth i l 0 = 40) by (rewrite <- Hsame; exact H0).
      match goal with
      | Hlvl : level = paren_level_upto i l |- _ => rewrite Hlvl
      | Hlvl : paren_level_upto i l = level |- _ => rewrite <- Hlvl
      end.
      unfold paren_level_upto.
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      unfold paren_delta.
      rewrite Hchar.
      simpl.
      lia.
    + dump_pre_spatial.
      assert (Hchar : Znth i l 0 = 40) by (rewrite <- Hsame; exact H0).
      unfold paren_nonnegative_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * match goal with
        | Hpref : paren_nonnegative_prefix i l |- _ =>
            apply Hpref;
            lia
        end.
      * assert (k = i) by lia.
        subst k.
        assert (Hstep : paren_level_upto (i + 1) l = level + 1).
        {
          match goal with
          | Hlvl : level = paren_level_upto i l |- _ => rewrite Hlvl
          | Hlvl : paren_level_upto i l = level |- _ => rewrite <- Hlvl
          end.
          unfold paren_level_upto.
          rewrite Z2Nat.inj_add by lia.
          replace (Z.to_nat 1) with 1%nat by reflexivity.
          replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
          simpl.
          replace (Z.of_nat (Z.to_nat i)) with i by lia.
          unfold paren_delta.
          rewrite Hchar.
          simpl.
          lia.
        }
        rewrite Hstep.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Hz : Zlength l = len, Hpre : problem_61_pre l |- _ =>
          unfold problem_61_pre in Hpre;
          rewrite Forall_forall in Hpre;
          assert (Hnth : nth_error l (Z.to_nat k) = Some (Znth k l 0));
          [ unfold Znth; apply nth_error_nth'; rewrite Zlength_correct in Hz; lia
          | ];
          assert (Hin : In (Znth k l 0) l) by (apply nth_error_In in Hnth; exact Hnth);
          specialize (Hpre _ Hin);
          destruct Hpre as [H40 | H41];
          lia
      end.
    + dump_pre_spatial.
      unfold problem_61_spec, bool_of, paren_balanced.
      rewrite Z.eqb_refl.
      assert (Hbal : paren_level_upto (Zlength l) l = 0 /\ paren_nonnegative_prefix (Zlength l) l).
      {
        split.
        - match goal with
          | Hz : Zlength l = len,
            Hlvl0 : level = 0,
            Hlvl : level = paren_level_upto len l |- _ =>
              rewrite Hz;
              rewrite <- Hlvl;
              exact Hlvl0
          end.
        - match goal with
          | Hz : Zlength l = len,
            Hpref : paren_nonnegative_prefix len l |- _ =>
              rewrite Hz;
              exact Hpref
          end.
      }
      tauto.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Hz : Zlength l = len, Hpre : problem_61_pre l |- _ =>
          unfold problem_61_pre in Hpre;
          rewrite Forall_forall in Hpre;
          assert (Hnth : nth_error l (Z.to_nat k) = Some (Znth k l 0));
          [ unfold Znth; apply nth_error_nth'; rewrite Zlength_correct in Hz; lia
          | ];
          assert (Hin : In (Znth k l 0) l) by (apply nth_error_In in Hnth; exact Hnth);
          specialize (Hpre _ Hin);
          destruct Hpre as [H40 | H41];
          lia
      end.
    + dump_pre_spatial.
      unfold problem_61_spec, bool_of, paren_balanced.
      simpl.
      assert (Hnobal : ~ (paren_level_upto (Zlength l) l = 0 /\ paren_nonnegative_prefix (Zlength l) l)).
      {
        intros [Hbal _].
        match goal with
        | Hneq : level <> 0,
          Hlvl : level = paren_level_upto len l,
          Hz : Zlength l = len |- _ =>
            rewrite Hz in Hbal;
            rewrite <- Hlvl in Hbal;
            apply Hneq;
            exact Hbal
        end.
      }
      split; [ discriminate | intro Hbal; exfalso; apply Hnobal; exact Hbal ].
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hsame : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  {
    unfold Znth.
    rewrite app_nth1.
    - reflexivity.
    - match goal with
      | Hz : Zlength l = len |- _ =>
          rewrite Zlength_correct in Hz;
          lia
      end.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Hz : Zlength l = len, Hpre : problem_61_pre l |- _ =>
          unfold problem_61_pre in Hpre;
          rewrite Forall_forall in Hpre;
          assert (Hnth : nth_error l (Z.to_nat k) = Some (Znth k l 0));
          [ unfold Znth; apply nth_error_nth'; rewrite Zlength_correct in Hz; lia
          | ];
          assert (Hin : In (Znth k l 0) l) by (apply nth_error_In in Hnth; exact Hnth);
          specialize (Hpre _ Hin);
          destruct Hpre as [H40 | H41];
          lia
      end.
    + dump_pre_spatial.
      unfold problem_61_spec, bool_of, paren_balanced.
      simpl.
      assert (Hnobal : ~ (paren_level_upto (Zlength l) l = 0 /\ paren_nonnegative_prefix (Zlength l) l)).
      {
        intros [_ Hbal].
        assert (Hchar : Znth i l 0 = 41) by (rewrite <- Hsame; exact H0).
        assert (Hstep : paren_level_upto (i + 1) l = level - 1).
        {
          rewrite H12.
          unfold paren_level_upto.
          rewrite Z2Nat.inj_add by lia.
          replace (Z.to_nat 1) with 1%nat by reflexivity.
          replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
          simpl.
          replace (Z.of_nat (Z.to_nat i)) with i by lia.
          unfold paren_delta.
          rewrite Hchar.
          simpl.
          lia.
        }
        specialize (Hbal i).
        rewrite Hstep in Hbal.
        lia.
      }
      split; [ discriminate | intro Hbal; exfalso; apply Hnobal; exact Hbal ].
Qed.

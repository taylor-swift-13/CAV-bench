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
From SimpleC.EE.CAV.verify_20260611_210111v_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_safety_wit_4 :
  p056_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  match goal with
  | H : level = bracket_balance (sublist 0 i l) |- _ => rename H into Hlevel
  end.
  match goal with
  | H : PrefixBalanced (sublist 0 i l) |- _ => rename H into Hpref
  end.
  match goal with
  | H : forall k : Z, 0 <= k < len -> Znth k l 0 = 60 \/ Znth k l 0 = 62 |- _ => rename H into Hchars
  end.
  assert (Hlevel_nonneg : 0 <= level).
  {
    rewrite Hlevel.
    unfold PrefixBalanced in Hpref.
    specialize (Hpref (sublist 0 i l) nil).
    rewrite app_nil_r in Hpref.
    apply Hpref.
    reflexivity.
  }
  assert (Hlevel_upper : level <= i).
  {
    rewrite Hlevel.
    assert (Hsub_len : Zlength (sublist 0 i l) = i).
    {
      rewrite Zlength_correct.
      rewrite sublist_length by lia.
      lia.
    }
    assert (Hsub_chars :
      forall k : Z,
        0 <= k < Zlength (sublist 0 i l) ->
        Znth k (sublist 0 i l) 0 = 60 \/ Znth k (sublist 0 i l) 0 = 62).
    {
      intros k Hk.
      rewrite Znth_sublist_lt by lia.
      apply Hchars.
      lia.
    }
    assert (Hbalance_len :
      forall p : list Z,
        (forall k : Z, 0 <= k < Zlength p -> Znth k p 0 = 60 \/ Znth k p 0 = 62) ->
        bracket_balance p <= Zlength p).
    {
      intros p.
      induction p as [| a p IHp]; intros Hpchars; simpl.
      - cbn. lia.
      - assert (Ha : a = 60 \/ a = 62).
        {
          assert (Hidx0 : 0 <= 0 < Zlength (a :: p)).
          {
            rewrite Zlength_correct.
            simpl.
            lia.
          }
          specialize (Hpchars 0 Hidx0).
          cbn in Hpchars.
          exact Hpchars.
        }
        assert (Hptail :
          forall k : Z, 0 <= k < Zlength p -> Znth k p 0 = 60 \/ Znth k p 0 = 62).
        {
          intros k Hk.
          assert (Hidxs : 0 <= k + 1 < Zlength (a :: p)).
          {
            destruct Hk as [Hk0 Hk1].
            rewrite Zlength_correct in Hk1.
            rewrite Zlength_correct.
            simpl.
            lia.
          }
          specialize (Hpchars (k + 1) Hidxs).
          rewrite Znth_cons in Hpchars by lia.
          replace (k + 1 - 1) with k in Hpchars by lia.
          exact Hpchars.
        }
        specialize (IHp Hptail).
        destruct Ha as [-> | ->].
        {
          unfold bracket_delta.
          destruct (Z.eq_dec 60 60); try congruence.
          destruct (Z.eq_dec 60 62); try congruence.
          rewrite Zlength_correct in IHp.
          rewrite Zlength_correct.
          change (1 + bracket_balance p <= Z.of_nat (S (Datatypes.length p))).
          lia.
        }
        {
          unfold bracket_delta.
          destruct (Z.eq_dec 62 60); try congruence.
          destruct (Z.eq_dec 62 62); try congruence.
          rewrite Zlength_correct in IHp.
          rewrite Zlength_correct.
          change (-1 + bracket_balance p <= Z.of_nat (S (Datatypes.length p))).
          lia.
        }
    }
    pose proof (Hbalance_len (sublist 0 i l) Hsub_chars) as Hbound.
    rewrite Hsub_len in Hbound.
    exact Hbound.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_safety_wit_7 :
  p056_correct_bracketing_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | H : level = bracket_balance (sublist 0 i l) |- _ => rename H into Hlevel
  end.
  match goal with
  | H : PrefixBalanced (sublist 0 i l) |- _ => rename H into Hpref
  end.
  match goal with
  | H : forall k : Z, 0 <= k < len -> Znth k l 0 = 60 \/ Znth k l 0 = 62 |- _ => rename H into Hchars
  end.
  assert (Hlevel_nonneg : 0 <= level).
  {
    rewrite Hlevel.
    unfold PrefixBalanced in Hpref.
    specialize (Hpref (sublist 0 i l) nil).
    rewrite app_nil_r in Hpref.
    apply Hpref.
    reflexivity.
  }
  assert (Hlevel_upper : level <= i).
  {
    rewrite Hlevel.
    assert (Hsub_len : Zlength (sublist 0 i l) = i).
    {
      rewrite Zlength_correct.
      rewrite sublist_length by lia.
      lia.
    }
    assert (Hsub_chars :
      forall k : Z,
        0 <= k < Zlength (sublist 0 i l) ->
        Znth k (sublist 0 i l) 0 = 60 \/ Znth k (sublist 0 i l) 0 = 62).
    {
      intros k Hk.
      rewrite Znth_sublist_lt by lia.
      apply Hchars.
      lia.
    }
    assert (Hbalance_len :
      forall p : list Z,
        (forall k : Z, 0 <= k < Zlength p -> Znth k p 0 = 60 \/ Znth k p 0 = 62) ->
        bracket_balance p <= Zlength p).
    {
      intros p.
      induction p as [| a p IHp]; intros Hpchars; simpl.
      - cbn. lia.
      - assert (Ha : a = 60 \/ a = 62).
        {
          assert (Hidx0 : 0 <= 0 < Zlength (a :: p)).
          {
            rewrite Zlength_correct.
            simpl.
            lia.
          }
          specialize (Hpchars 0 Hidx0).
          cbn in Hpchars.
          exact Hpchars.
        }
        assert (Hptail :
          forall k : Z, 0 <= k < Zlength p -> Znth k p 0 = 60 \/ Znth k p 0 = 62).
        {
          intros k Hk.
          assert (Hidxs : 0 <= k + 1 < Zlength (a :: p)).
          {
            destruct Hk as [Hk0 Hk1].
            rewrite Zlength_correct in Hk1.
            rewrite Zlength_correct.
            simpl.
            lia.
          }
          specialize (Hpchars (k + 1) Hidxs).
          rewrite Znth_cons in Hpchars by lia.
          replace (k + 1 - 1) with k in Hpchars by lia.
          exact Hpchars.
        }
        specialize (IHp Hptail).
        destruct Ha as [-> | ->].
        {
          unfold bracket_delta.
          destruct (Z.eq_dec 60 60); try congruence.
          destruct (Z.eq_dec 60 62); try congruence.
          rewrite Zlength_correct in IHp.
          rewrite Zlength_correct.
          change (1 + bracket_balance p <= Z.of_nat (S (Datatypes.length p))).
          lia.
        }
        {
          unfold bracket_delta.
          destruct (Z.eq_dec 62 60); try congruence.
          destruct (Z.eq_dec 62 62); try congruence.
          rewrite Zlength_correct in IHp.
          rewrite Zlength_correct.
          change (-1 + bracket_balance p <= Z.of_nat (S (Datatypes.length p))).
          lia.
        }
    }
    pose proof (Hbalance_len (sublist 0 i l) Hsub_chars) as Hbound.
    rewrite Hsub_len in Hbound.
    exact Hbound.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 :
  p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((&( "n")) # Int |-> len).
    cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. unfold PrefixBalanced. intros prefix suffix Heq.
      change (sublist 0 0 l) with (@nil Z) in Heq.
      symmetry in Heq.
      apply app_eq_nil in Heq.
      destruct Heq as [-> ->].
      simpl. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 :
  p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcur : Znth i l 0 = 60 \/ Znth i l 0 = 62).
  {
    apply H11.
    lia.
  }
  assert (Hcur_app : Znth i (l ++ 0 :: nil) 0 = 60 \/ Znth i (l ++ 0 :: nil) 0 = 62).
  {
    destruct Hcur as [Hcur | Hcur];
      [left | right];
      rewrite app_Znth1 by (rewrite H9; lia);
      exact Hcur.
  }
  destruct Hcur_app as [Hcur_app | Hcur_app]; congruence.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 :
  p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  match goal with
  | H : level = 0 |- _ => rename H into Hlevel0
  end.
  match goal with
  | H : i >= len |- _ => rename H into Hige
  end.
  match goal with
  | H : level = bracket_balance (sublist 0 i l) |- _ => rename H into Hbal
  end.
  match goal with
  | H : PrefixBalanced (sublist 0 i l) |- _ => rename H into Hpref
  end.
  match goal with
  | H : Zlength l = len |- _ => rename H into Hlen
  end.
  assert (Hi_eq : i = len) by lia.
  subst i.
  rewrite Zlength_correct in Hlen.
  assert (Hsub_full : sublist 0 len l = l).
  {
    unfold sublist.
    simpl.
    rewrite firstn_all2 by lia.
    reflexivity.
  }
  rewrite Hsub_full in Hpref.
  rewrite Hsub_full in Hbal.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold CorrectBracketing.
      split.
      * exact Hpref.
      * rewrite Hlevel0 in Hbal. symmetry. exact Hbal.
    all: match goal with |- ?G => idtac G end.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 :
  p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  match goal with
  | H : level <> 0 |- _ => rename H into Hlevelnz
  end.
  match goal with
  | H : i >= len |- _ => rename H into Hige
  end.
  match goal with
  | H : level = bracket_balance (sublist 0 i l) |- _ => rename H into Hbal
  end.
  match goal with
  | H : PrefixBalanced (sublist 0 i l) |- _ => rename H into Hpref
  end.
  match goal with
  | H : Zlength l = len |- _ => rename H into Hlen
  end.
  assert (Hi_eq : i = len) by lia.
  subst i.
  rewrite Zlength_correct in Hlen.
  assert (Hsub_full : sublist 0 len l = l).
  {
    unfold sublist.
    simpl.
    rewrite firstn_all2 by lia.
    reflexivity.
  }
  rewrite Hsub_full in Hpref.
  rewrite Hsub_full in Hbal.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold IncorrectBracketing, CorrectBracketing.
      intro Hcontra.
      destruct Hcontra as [_ Hbal0].
      rewrite <- Hbal in Hbal0.
      congruence.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 :
  p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  match goal with
  | H : level = bracket_balance (sublist 0 i l) |- _ => rename H into Hbal
  end.
  match goal with
  | H : PrefixBalanced (sublist 0 i l) |- _ => rename H into Hpref
  end.
  assert (0 <= level) as Hlevel_nonneg.
  {
    rewrite Hbal.
    unfold PrefixBalanced in Hpref.
    specialize (Hpref (sublist 0 i l) nil).
    rewrite app_nil_r in Hpref.
    apply Hpref.
    reflexivity.
  }
  lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_5 :
  p056_correct_bracketing_return_wit_5.
Proof.
  pre_process.
  match goal with
  | H : level = bracket_balance (sublist 0 i l) |- _ => rename H into Hbal
  end.
  match goal with
  | H : PrefixBalanced (sublist 0 i l) |- _ => rename H into Hpref
  end.
  assert (0 <= level) as Hlevel_nonneg.
  {
    rewrite Hbal.
    unfold PrefixBalanced in Hpref.
    specialize (Hpref (sublist 0 i l) nil).
    rewrite app_nil_r in Hpref.
    apply Hpref.
    reflexivity.
  }
  lia.
Qed.

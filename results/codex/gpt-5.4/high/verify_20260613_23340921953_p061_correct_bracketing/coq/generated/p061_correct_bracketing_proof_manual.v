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
From SimpleC.EE.CAV.verify_20260613_23340921953_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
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
  pre_process.
  assert (Hlevel_nonneg : 0 <= level).
  {
    destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
    - subst i.
      rewrite H9.
      unfold paren_level_upto.
      simpl.
      lia.
    - unfold paren_nonnegative_prefix in H10.
      specialize (H10 (i - 1)).
      assert (0 <= i - 1 < i) by lia.
      specialize (H10 H11).
      replace (i - 1 + 1) with i in H10 by lia.
      rewrite H9.
      exact H10.
  }
  assert (Hlevel_le_i : level <= i).
  {
    rewrite H9.
    unfold paren_level_upto.
    assert (Hbound : forall n, paren_level_upto_nat n l <= Z.of_nat n).
    {
      intro n.
      induction n as [| n IH].
      - simpl. lia.
      - simpl.
        assert (Hdelta : paren_delta (Znth (Z.of_nat n) l 0) <= 1).
        {
          unfold paren_delta.
          destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40) eqn:E40;
          destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41) eqn:E41;
          simpl;
          lia.
        }
        lia.
    }
    specialize (Hbound (Z.to_nat i)).
    rewrite Z2Nat.id in Hbound by lia.
    exact Hbound.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_safety_wit_7 : p061_correct_bracketing_safety_wit_7.
Proof.
  pre_process.
  assert (Hlevel_nonneg : 0 <= level).
  {
    destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
    - subst i.
      rewrite H10.
      unfold paren_level_upto.
      simpl.
      lia.
    - unfold paren_nonnegative_prefix in H11.
      specialize (H11 (i - 1)).
      assert (0 <= i - 1 < i) by lia.
      specialize (H11 H12).
      replace (i - 1 + 1) with i in H11 by lia.
      rewrite H10.
      exact H11.
  }
  assert (Hlevel_le_i : level <= i).
  {
    rewrite H10.
    unfold paren_level_upto.
    assert (Hbound : forall n, paren_level_upto_nat n l <= Z.of_nat n).
    {
      intro n.
      induction n as [| n IH].
      - simpl. lia.
      - simpl.
        assert (Hdelta : paren_delta (Znth (Z.of_nat n) l 0) <= 1).
        {
          unfold paren_delta.
          destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40) eqn:E40;
          destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41) eqn:E41;
          simpl;
          lia.
        }
        lia.
    }
    specialize (Hbound (Z.to_nat i)).
    rewrite Z2Nat.id in Hbound by lia.
    exact Hbound.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold paren_level_upto.
      simpl.
      lia.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix.
      intros k Hk.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - exfalso.
    unfold problem_61_pre in H7.
    rewrite app_Znth1 in H0 by (rewrite H5; lia).
    rewrite app_Znth1 in H1 by (rewrite H5; lia).
    assert (Hfor_Znth :
      forall xs j,
        Forall (fun c => c = 40 \/ c = 41) xs ->
        0 <= j < Zlength xs ->
        Znth j xs 0 = 40 \/ Znth j xs 0 = 41).
    {
      intros xs j Hall.
      revert j.
      induction Hall as [| x xs Hx Hall IH]; intros j Hj.
      - rewrite Zlength_nil in Hj. lia.
      - destruct j.
        + simpl. exact Hx.
        + rewrite Znth_cons by lia. apply IH. rewrite Zlength_cons in Hj. lia.
        + lia.
    }
    assert (Hi_range : 0 <= i < Zlength l) by (rewrite H5; lia).
    pose proof (Hfor_Znth l i H7 Hi_range) as Hchr.
    destruct Hchr; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold paren_level_upto in H11.
      unfold paren_level_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl in H11.
      simpl.
      unfold paren_delta.
      rewrite H0.
      rewrite Z.eqb_refl.
      lia.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H12. lia.
      * assert (k = i) by lia. subst k.
        unfold paren_level_upto in H11.
        unfold paren_level_upto.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl in H11.
        simpl.
        unfold paren_delta.
        rewrite H0.
        rewrite Z.eqb_refl.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold paren_level_upto in H9.
      unfold paren_level_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl in H9.
      simpl.
      unfold paren_delta.
      rewrite H.
      rewrite Z.eqb_refl.
      lia.
    + dump_pre_spatial.
      unfold paren_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H10. lia.
      * assert (k = i) by lia. subst k.
        unfold paren_level_upto in H9.
        unfold paren_level_upto.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl in H9.
        simpl.
        unfold paren_delta.
        rewrite H.
        rewrite Z.eqb_refl.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_61_spec, bool_of, paren_balanced.
      split.
      * intro _.
        split.
        -- assert (Hi : i = len) by lia. subst i.
           rewrite <- H in H5.
           symmetry; exact H5.
        -- assert (Hi : i = len) by lia. subst i.
           exact H6.
      * intro _. reflexivity.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_61_spec, bool_of, paren_balanced.
      split.
      * intro Hb. discriminate Hb.
      * intro Hbal.
        destruct Hbal as [Hz _].
        assert (Hi : i = len) by lia. subst i.
        rewrite <- H5 in Hz.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      exfalso.
      unfold problem_61_pre in H7.
      rewrite app_Znth1 in H0 by (rewrite H6; lia).
      rewrite app_Znth1 in H1 by (rewrite H6; lia).
      assert (Hfor_Znth :
        forall xs j,
          Forall (fun c => c = 40 \/ c = 41) xs ->
          0 <= j < Zlength xs ->
          Znth j xs 0 = 40 \/ Znth j xs 0 = 41).
      {
        intros xs j Hall.
        revert j.
        induction Hall as [| x xs Hx Hall IH]; intros j Hj.
        - rewrite Zlength_nil in Hj. lia.
        - destruct j.
          + simpl. exact Hx.
          + rewrite Znth_cons by lia. apply IH. rewrite Zlength_cons in Hj. lia.
          + lia.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H6; lia).
      pose proof (Hfor_Znth l i H7 Hi_range) as Hchr.
      destruct Hchr; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_4 : p061_correct_bracketing_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold problem_61_spec, bool_of, paren_balanced.
      split.
      * intro Hb. discriminate Hb.
      * intro Hbal.
        destruct Hbal as [_ Hpref].
        unfold paren_nonnegative_prefix in Hpref.
        specialize (Hpref i).
        assert (Hrange : 0 <= i < len) by lia.
        specialize (Hpref Hrange).
        unfold paren_level_upto in Hpref.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) in Hpref by lia.
        simpl in Hpref.
        rewrite <- H6 in Hpref.
        unfold paren_delta in Hpref.
        rewrite H0 in Hpref.
        rewrite Z.eqb_refl in Hpref.
        lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_5 : p061_correct_bracketing_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      exfalso.
      assert (Hlevel_nonneg : 0 <= level).
      { unfold paren_nonnegative_prefix in H6.
        destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
        - subst i.
          rewrite H5.
          unfold paren_level_upto.
          simpl.
          lia.
        - specialize (H6 (i - 1)).
          assert (0 <= i - 1 < i) by lia.
          specialize (H6 H7).
          rewrite H5 in H6.
          lia. }
      lia.
Qed.

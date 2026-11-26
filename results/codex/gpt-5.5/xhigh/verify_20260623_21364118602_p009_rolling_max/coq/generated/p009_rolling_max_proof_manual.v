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
From SimpleC.EE.CAV.verify_20260623_21364118602_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  change (sublist 0 0 (@nil Z)) with (@nil Z).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int  |-> INT_MIN).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_seg out_pre 0 out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    cbv [problem_9_spec].
    split.
    + rewrite Zlength_sublist by lia.
      reflexivity.
    + intros k Hk.
      change (Zlength (@nil Z)) with 0 in Hk.
      lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hprefix_i : prefix_max_at lv i max_2).
  {
    unfold prefix_max_at in *.
    destruct H18 as [Hall [j [Hj Hz]]].
    split.
    - intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      + exact H.
      + apply Hall; lia.
    - exists j; split; [lia | exact Hz].
  }
  assert (Hstep : problem_9_spec (sublist 0 (i + 1) lv)
                                  (out_prefix_2 ++ max_2 :: nil)).
  {
    unfold problem_9_spec in *.
    destruct H16 as [Hlen_spec Hall_spec].
    split.
    - rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H11.
      rewrite Zlength_sublist by lia.
      lia.
    - intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      + assert (Hk_old : 0 <= k < Zlength out_prefix_2) by lia.
        specialize (Hall_spec k Hk_old).
        unfold prefix_max_at in *.
        destruct Hall_spec as [Hall_old [j [Hj Hz]]].
        rewrite app_Znth1 by lia.
        split.
        * intros j0 Hj0.
          specialize (Hall_old j0 Hj0).
          rewrite Znth_sublist in Hall_old by lia.
          rewrite Znth_sublist by lia.
          exact Hall_old.
        * exists j.
          split; [lia |].
          rewrite Znth_sublist in Hz by lia.
          rewrite Znth_sublist by lia.
          exact Hz.
      + assert (Hki_eq : k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_prefix_2) with 0 by lia.
        simpl.
        unfold prefix_max_at in *.
        destruct H18 as [Hall [j [Hj Hz]]].
        split.
        * intros j0 Hj0.
          rewrite Znth_sublist by lia.
          destruct (Z.eq_dec j0 i) as [-> | Hneq].
          -- replace (i + 0) with i by lia.
             change (Znth i lv 0 <= max_2).
             exact H.
          -- apply Hall; lia.
        * exists j.
          split; [lia |].
          rewrite Znth_sublist by lia.
          replace (j + 0) with j by lia.
          exact Hz.
  }
  Left.
  Exists max_2 (out_prefix_2 ++ max_2 :: nil).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int  |-> max_2).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.full out_pre (i + 1) (out_prefix_2 ++ max_2 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try exact Hstep;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    replace (i + 1 - 1) with i by lia.
    exact Hprefix_i.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  rewrite H17 in *.
  clear H17.
  assert (Hcur_bound : INT_MIN <= Znth 0 lv 0 <= INT_MAX).
  {
    unfold list_int_range in H15.
    assert (Hi_nat : (Z.to_nat 0 < length lv)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite <- H8.
      exact H0.
    }
    specialize (H15 (Z.to_nat 0) Hi_nat).
    change (Znth 0 lv 0) with (nth (Z.to_nat 0) lv 0).
    exact H15.
  }
  assert (Hcur_eq : Znth 0 lv 0 = INT_MIN) by lia.
  assert (Hprefix_0 : prefix_max_at lv 0 INT_MIN).
  {
    unfold prefix_max_at.
    split.
    - intros j Hj.
      assert (j = 0) by lia.
      subst j.
      lia.
    - exists 0.
      split; [lia | exact Hcur_eq].
  }
  assert (Hstep : problem_9_spec (sublist 0 (0 + 1) lv)
                                  (out_prefix_2 ++ INT_MIN :: nil)).
  {
    unfold problem_9_spec.
    split.
    - rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H11.
      rewrite Zlength_sublist by lia.
      reflexivity.
    - intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      rewrite H11 in Hk.
      assert (k = 0) by lia.
      subst k.
      rewrite app_Znth2 by lia.
      replace (0 - Zlength out_prefix_2) with 0 by lia.
      change (prefix_max_at (sublist 0 (0 + 1) lv) 0 INT_MIN).
      unfold prefix_max_at.
      split.
      + intros j Hj.
        assert (j = 0) by lia.
        subst j.
        rewrite Znth_sublist by lia.
        replace (0 + 0) with 0 by lia.
        rewrite Hcur_eq.
        lia.
      + exists 0.
        split; [lia |].
        rewrite Znth_sublist by lia.
        replace (0 + 0) with 0 by lia.
        exact Hcur_eq.
  }
  Left.
  Exists (out_prefix_2 ++ INT_MIN :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.full out_pre (0 + 1) (out_prefix_2 ++ INT_MIN :: nil)).
    cancel (IntArray.undef_seg out_pre (0 + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try exact Hstep;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_3 : p009_rolling_max_entail_wit_2_3.
Proof.
  pre_process.
  rewrite H17 in *.
  clear H17.
  assert (Hcur_bound : INT_MIN <= Znth 0 lv 0 <= INT_MAX).
  {
    unfold list_int_range in H15.
    assert (Hi_nat : (Z.to_nat 0 < length lv)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite <- H8.
      exact H0.
    }
    specialize (H15 (Z.to_nat 0) Hi_nat).
    change (Znth 0 lv 0) with (nth (Z.to_nat 0) lv 0).
    exact H15.
  }
  assert (Hprefix_0 : prefix_max_at lv 0 (Znth 0 lv 0)).
  {
    unfold prefix_max_at.
    split.
    - intros j Hj.
      assert (j = 0) by lia.
      subst j.
      lia.
    - exists 0.
      split; [lia | reflexivity].
  }
  assert (Hstep : problem_9_spec (sublist 0 (0 + 1) lv)
                                  (out_prefix_2 ++ Znth 0 lv 0 :: nil)).
  {
    unfold problem_9_spec.
    split.
    - rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H11.
      rewrite Zlength_sublist by lia.
      reflexivity.
    - intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      rewrite H11 in Hk.
      assert (k = 0) by lia.
      subst k.
      rewrite app_Znth2 by lia.
      replace (0 - Zlength out_prefix_2) with 0 by lia.
      change (prefix_max_at (sublist 0 (0 + 1) lv) 0 (Znth 0 lv 0)).
      unfold prefix_max_at.
      split.
      + intros j Hj.
        assert (j = 0) by lia.
        subst j.
        rewrite Znth_sublist by lia.
        replace (0 + 0) with 0 by lia.
        lia.
      + exists 0.
        split; [lia |].
        rewrite Znth_sublist by lia.
        replace (0 + 0) with 0 by lia.
        reflexivity.
  }
  Left.
  Exists (Znth 0 lv 0) (out_prefix_2 ++ Znth 0 lv 0 :: nil).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int  |-> Znth 0 lv 0).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.full out_pre (0 + 1) (out_prefix_2 ++ Znth 0 lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (0 + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try exact Hstep;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_4 : p009_rolling_max_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hcur_bound : INT_MIN <= Znth i lv 0 <= INT_MAX).
  {
    unfold list_int_range in H15.
    assert (Hi_nat : (Z.to_nat i < length lv)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite <- H8.
      exact H0.
    }
    specialize (H15 (Z.to_nat i) Hi_nat).
    change (Znth i lv 0) with (nth (Z.to_nat i) lv 0).
    exact H15.
  }
  assert (Hprefix_i : prefix_max_at lv i (Znth i lv 0)).
  {
    unfold prefix_max_at in *.
    destruct H18 as [Hall [j [Hj Hz]]].
    split.
    - intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      + lia.
      + specialize (Hall k ltac:(lia)).
        lia.
    - exists i; split; [lia | reflexivity].
  }
  assert (Hstep : problem_9_spec (sublist 0 (i + 1) lv)
                                  (out_prefix_2 ++ Znth i lv 0 :: nil)).
  {
    unfold problem_9_spec in *.
    destruct H16 as [Hlen_spec Hall_spec].
    split.
    - rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H11.
      rewrite Zlength_sublist by lia.
      lia.
    - intros k Hk.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      + assert (Hk_old : 0 <= k < Zlength out_prefix_2) by lia.
        specialize (Hall_spec k Hk_old).
        unfold prefix_max_at in *.
        destruct Hall_spec as [Hall_old [j [Hj Hz]]].
        rewrite app_Znth1 by lia.
        split.
        * intros j0 Hj0.
          specialize (Hall_old j0 Hj0).
          rewrite Znth_sublist in Hall_old by lia.
          rewrite Znth_sublist by lia.
          exact Hall_old.
        * exists j.
          split; [lia |].
          rewrite Znth_sublist in Hz by lia.
          rewrite Znth_sublist by lia.
          exact Hz.
      + assert (Hki_eq : k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_prefix_2) with 0 by lia.
        simpl.
        unfold prefix_max_at in *.
        destruct H18 as [Hall [j [Hj Hz]]].
        split.
        * intros j0 Hj0.
          rewrite Znth_sublist by lia.
          destruct (Z.eq_dec j0 i) as [-> | Hneq].
          -- replace (i + 0) with i by lia.
             change (Znth i lv 0 <= Znth i lv 0).
             lia.
          -- specialize (Hall j0 ltac:(lia)).
             replace (j0 + 0) with j0 by lia.
             change (Znth j0 lv 0 <= Znth i lv 0).
             lia.
        * exists i.
          split; [lia |].
          rewrite Znth_sublist by lia.
          replace (i + 0) with i by lia.
          reflexivity.
  }
  Left.
  Exists (Znth i lv 0) (out_prefix_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int  |-> Znth i lv 0).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.full out_pre (i + 1) (out_prefix_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try exact Hstep;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    replace (i + 1 - 1) with i by lia.
    exact Hprefix_i.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  rewrite Hi in *.
  clear Hi.
  assert (Hspec : problem_9_spec lv out_prefix).
  {
    replace lv with (sublist 0 numbers_size_pre lv).
    - exact H15.
    - apply sublist_self.
      exact H7.
  }
  Exists out_prefix.
  rewrite <- H0.
  rewrite <- H1.
  rewrite <- H2.
  rewrite <- H3.
  rewrite H6.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.full out_pre numbers_size_pre out_prefix).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_2 : p009_rolling_max_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  rewrite Hi in *.
  clear Hi.
  rewrite H16 in *.
  clear H16.
  assert (Hspec : problem_9_spec lv out_prefix).
  {
    replace lv with (sublist 0 0 lv).
    - exact H15.
    - apply sublist_self.
      rewrite <- H7.
      reflexivity.
  }
  Exists out_prefix.
  rewrite <- H0.
  rewrite <- H1.
  rewrite <- H2.
  rewrite <- H3.
  rewrite H6.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre 0 lv).
    cancel (IntArray.full out_pre 0 out_prefix).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity.
Qed.

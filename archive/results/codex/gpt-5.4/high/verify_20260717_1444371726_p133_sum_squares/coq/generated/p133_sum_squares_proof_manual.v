Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260717_1444371726_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [Hdpos _].
    right; lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [Hdpos _].
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [Hdpos _].
    right; lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH6.
    destruct PreH6 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [Hdpos _].
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
    { apply Z.ltb_lt; lia. }
    rewrite Hltb in Hz.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
    { apply Z.ltb_lt; lia. }
    rewrite Hltb in Hz.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [_ Hnext_bounds]]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    assert
      (Hprefix_step :
         sum_squares_ratio_133
           (firstn (Z.to_nat i) nums)
           (firstn (Z.to_nat i) dens) +
         ((((Znth i nums 0) ÷ (Znth i dens 0)) + 1) *
          (((Znth i nums 0) ÷ (Znth i dens 0)) + 1)) =
         sum_squares_ratio_133
           (firstn (Z.to_nat (i + 1)) nums)
           (firstn (Z.to_nat (i + 1)) dens)).
    {
      assert
        (Happ :
           forall xs ys n d,
             length xs = length ys ->
             sum_squares_ratio_133 (xs ++ n :: nil) (ys ++ d :: nil) =
             sum_squares_ratio_133 xs ys +
             ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        intros xs.
        induction xs as [|x xs IH]; intros ys n d Hlen.
        - destruct ys as [|y ys]; [simpl; lia|discriminate].
        - destruct ys as [|y ys]; [discriminate|].
          simpl in Hlen.
          inversion Hlen as [Htl].
          simpl.
          rewrite IH by exact Htl.
          lia.
      }
      assert
        (Hnums_step :
           firstn (Z.to_nat (i + 1)) nums =
           firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i nums) by lia.
        rewrite (sublist_single 0 i nums) by lia.
        reflexivity.
      }
      assert
        (Hdens_step :
           firstn (Z.to_nat (i + 1)) dens =
           firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i dens) by lia.
        rewrite (sublist_single 0 i dens) by lia.
        reflexivity.
      }
      assert
        (Hlen_prefix :
           length (firstn (Z.to_nat i) nums) =
           length (firstn (Z.to_nat i) dens)).
      {
        rewrite !length_firstn.
        assert (Hnums_len : length nums = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH5. lia. }
        assert (Hdens_len : length dens = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH6. lia. }
        rewrite Hnums_len, Hdens_len.
        assert (Hi_nat : (Z.to_nat i <= Z.to_nat size_pre)%nat).
        { apply Nat2Z.inj_le. rewrite !Z2Nat.id by lia. lia. }
        rewrite !Nat.min_l by exact Hi_nat.
        reflexivity.
      }
      rewrite Hnums_step, Hdens_step.
      rewrite Happ by exact Hlen_prefix.
      unfold ceil_ratio_133.
      assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
      { apply Z.ltb_lt; lia. }
      rewrite Hltb.
      reflexivity.
    }
    rewrite Hprefix_step.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [_ Hnext_bounds]]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    assert
      (Hprefix_step :
         sum_squares_ratio_133
           (firstn (Z.to_nat i) nums)
           (firstn (Z.to_nat i) dens) +
         ((((Znth i nums 0) ÷ (Znth i dens 0)) + 1) *
          (((Znth i nums 0) ÷ (Znth i dens 0)) + 1)) =
         sum_squares_ratio_133
           (firstn (Z.to_nat (i + 1)) nums)
           (firstn (Z.to_nat (i + 1)) dens)).
    {
      assert
        (Happ :
           forall xs ys n d,
             length xs = length ys ->
             sum_squares_ratio_133 (xs ++ n :: nil) (ys ++ d :: nil) =
             sum_squares_ratio_133 xs ys +
             ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        intros xs.
        induction xs as [|x xs IH]; intros ys n d Hlen.
        - destruct ys as [|y ys]; [simpl; lia|discriminate].
        - destruct ys as [|y ys]; [discriminate|].
          simpl in Hlen.
          inversion Hlen as [Htl].
          simpl.
          rewrite IH by exact Htl.
          lia.
      }
      assert
        (Hnums_step :
           firstn (Z.to_nat (i + 1)) nums =
           firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i nums) by lia.
        rewrite (sublist_single 0 i nums) by lia.
        reflexivity.
      }
      assert
        (Hdens_step :
           firstn (Z.to_nat (i + 1)) dens =
           firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i dens) by lia.
        rewrite (sublist_single 0 i dens) by lia.
        reflexivity.
      }
      assert
        (Hlen_prefix :
           length (firstn (Z.to_nat i) nums) =
           length (firstn (Z.to_nat i) dens)).
      {
        rewrite !length_firstn.
        assert (Hnums_len : length nums = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH5. lia. }
        assert (Hdens_len : length dens = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH6. lia. }
        rewrite Hnums_len, Hdens_len.
        assert (Hi_nat : (Z.to_nat i <= Z.to_nat size_pre)%nat).
        { apply Nat2Z.inj_le. rewrite !Z2Nat.id by lia. lia. }
        rewrite !Nat.min_l by exact Hi_nat.
        reflexivity.
      }
      rewrite Hnums_step, Hdens_step.
      rewrite Happ by exact Hlen_prefix.
      unfold ceil_ratio_133.
      assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
      { apply Z.ltb_lt; lia. }
      rewrite Hltb.
      reflexivity.
    }
    rewrite Hprefix_step.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [Hzsq _]]]].
    unfold ceil_ratio_133 in Hzsq.
    assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
    { apply Z.ltb_lt; lia. }
    rewrite Hltb in Hzsq.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [Hzsq _]]]].
    unfold ceil_ratio_133 in Hzsq.
    assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
    { apply Z.ltb_lt; lia. }
    rewrite Hltb in Hzsq.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [_ Hnext_bounds]]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    assert
      (Hprefix_step :
         sum_squares_ratio_133
           (firstn (Z.to_nat i) nums)
           (firstn (Z.to_nat i) dens) +
         (((Znth i nums 0) ÷ (Znth i dens 0)) *
          ((Znth i nums 0) ÷ (Znth i dens 0))) =
         sum_squares_ratio_133
           (firstn (Z.to_nat (i + 1)) nums)
           (firstn (Z.to_nat (i + 1)) dens)).
    {
      assert
        (Happ :
           forall xs ys n d,
             length xs = length ys ->
             sum_squares_ratio_133 (xs ++ n :: nil) (ys ++ d :: nil) =
             sum_squares_ratio_133 xs ys +
             ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        intros xs.
        induction xs as [|x xs IH]; intros ys n d Hlen.
        - destruct ys as [|y ys]; [simpl; lia|discriminate].
        - destruct ys as [|y ys]; [discriminate|].
          simpl in Hlen.
          inversion Hlen as [Htl].
          simpl.
          rewrite IH by exact Htl.
          lia.
      }
      assert
        (Hnums_step :
           firstn (Z.to_nat (i + 1)) nums =
           firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i nums) by lia.
        rewrite (sublist_single 0 i nums) by lia.
        reflexivity.
      }
      assert
        (Hdens_step :
           firstn (Z.to_nat (i + 1)) dens =
           firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i dens) by lia.
        rewrite (sublist_single 0 i dens) by lia.
        reflexivity.
      }
      assert
        (Hlen_prefix :
           length (firstn (Z.to_nat i) nums) =
           length (firstn (Z.to_nat i) dens)).
      {
        rewrite !length_firstn.
        assert (Hnums_len : length nums = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH5. lia. }
        assert (Hdens_len : length dens = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH6. lia. }
        rewrite Hnums_len, Hdens_len.
        assert (Hi_nat : (Z.to_nat i <= Z.to_nat size_pre)%nat).
        { apply Nat2Z.inj_le. rewrite !Z2Nat.id by lia. lia. }
        rewrite !Nat.min_l by exact Hi_nat.
        reflexivity.
      }
      rewrite Hnums_step, Hdens_step.
      rewrite Happ by exact Hlen_prefix.
      unfold ceil_ratio_133.
      assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = false).
      { apply Z.ltb_ge; lia. }
      rewrite Hltb.
      reflexivity.
    }
    rewrite Hprefix_step.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [_ Hnext_bounds]]]].
    unfold problem_133_prefix_z in PreH10.
    subst sum.
    assert
      (Hprefix_step :
         sum_squares_ratio_133
           (firstn (Z.to_nat i) nums)
           (firstn (Z.to_nat i) dens) +
         (((Znth i nums 0) ÷ (Znth i dens 0)) *
          ((Znth i nums 0) ÷ (Znth i dens 0))) =
         sum_squares_ratio_133
           (firstn (Z.to_nat (i + 1)) nums)
           (firstn (Z.to_nat (i + 1)) dens)).
    {
      assert
        (Happ :
           forall xs ys n d,
             length xs = length ys ->
             sum_squares_ratio_133 (xs ++ n :: nil) (ys ++ d :: nil) =
             sum_squares_ratio_133 xs ys +
             ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        intros xs.
        induction xs as [|x xs IH]; intros ys n d Hlen.
        - destruct ys as [|y ys]; [simpl; lia|discriminate].
        - destruct ys as [|y ys]; [discriminate|].
          simpl in Hlen.
          inversion Hlen as [Htl].
          simpl.
          rewrite IH by exact Htl.
          lia.
      }
      assert
        (Hnums_step :
           firstn (Z.to_nat (i + 1)) nums =
           firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i nums) by lia.
        rewrite (sublist_single 0 i nums) by lia.
        reflexivity.
      }
      assert
        (Hdens_step :
           firstn (Z.to_nat (i + 1)) dens =
           firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i dens) by lia.
        rewrite (sublist_single 0 i dens) by lia.
        reflexivity.
      }
      assert
        (Hlen_prefix :
           length (firstn (Z.to_nat i) nums) =
           length (firstn (Z.to_nat i) dens)).
      {
        rewrite !length_firstn.
        assert (Hnums_len : length nums = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH5. lia. }
        assert (Hdens_len : length dens = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH6. lia. }
        rewrite Hnums_len, Hdens_len.
        assert (Hi_nat : (Z.to_nat i <= Z.to_nat size_pre)%nat).
        { apply Nat2Z.inj_le. rewrite !Z2Nat.id by lia. lia. }
        rewrite !Nat.min_l by exact Hi_nat.
        reflexivity.
      }
      rewrite Hnums_step, Hdens_step.
      rewrite Happ by exact Hlen_prefix.
      unfold ceil_ratio_133.
      assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = false).
      { apply Z.ltb_ge; lia. }
      rewrite Hltb.
      reflexivity.
    }
    rewrite Hprefix_step.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [Hzsq _]]]].
    unfold ceil_ratio_133 in Hzsq.
    assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = false).
    { apply Z.ltb_ge; lia. }
    rewrite Hltb in Hzsq.
    lia.
  - dump_pre_spatial.
    unfold problem_133_pre_z in PreH7.
    destruct PreH7 as [_ Hrange].
    specialize (Hrange i ltac:(lia)).
    cbn zeta in Hrange.
    destruct Hrange as [_ [_ [_ [Hzsq _]]]].
    unfold ceil_ratio_133 in Hzsq.
    assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = false).
    { apply Z.ltb_ge; lia. }
    rewrite Hltb in Hzsq.
    lia.
Qed.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
    + dump_pre_spatial; exact PreH7.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold problem_133_prefix_z in *.
      subst sum.
      assert
        (Happ :
           forall xs ys n d,
             length xs = length ys ->
             sum_squares_ratio_133 (xs ++ n :: nil) (ys ++ d :: nil) =
             sum_squares_ratio_133 xs ys +
             ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        intros xs.
        induction xs as [|x xs IH]; intros ys n d Hlen.
        - destruct ys as [|y ys]; [simpl; lia|discriminate].
        - destruct ys as [|y ys]; [discriminate|].
          simpl in Hlen.
          inversion Hlen as [Htl].
          simpl.
          rewrite IH by exact Htl.
          lia.
      }
      assert
        (Hnums_step :
           firstn (Z.to_nat (i + 1)) nums =
           firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i nums) by lia.
        rewrite (sublist_single 0 i nums) by lia.
        reflexivity.
      }
      assert
        (Hdens_step :
           firstn (Z.to_nat (i + 1)) dens =
           firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i dens) by lia.
        rewrite (sublist_single 0 i dens) by lia.
        reflexivity.
      }
      assert
        (Hlen_prefix :
           length (firstn (Z.to_nat i) nums) =
           length (firstn (Z.to_nat i) dens)).
      {
        rewrite !length_firstn.
        assert (Hnums_len : length nums = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH5. lia. }
        assert (Hdens_len : length dens = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH6. lia. }
        rewrite Hnums_len, Hdens_len.
        assert (Hi_nat : (Z.to_nat i <= Z.to_nat size_pre)%nat).
        { apply Nat2Z.inj_le. rewrite !Z2Nat.id by lia. lia. }
        rewrite !Nat.min_l by exact Hi_nat.
        reflexivity.
      }
      rewrite Hnums_step, Hdens_step.
      rewrite Happ by exact Hlen_prefix.
      unfold ceil_ratio_133.
      assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = true).
      { apply Z.ltb_lt; lia. }
      rewrite Hltb.
      reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
    + dump_pre_spatial; exact PreH7.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold problem_133_prefix_z in *.
      subst sum.
      assert
        (Happ :
           forall xs ys n d,
             length xs = length ys ->
             sum_squares_ratio_133 (xs ++ n :: nil) (ys ++ d :: nil) =
             sum_squares_ratio_133 xs ys +
             ceil_ratio_133 n d * ceil_ratio_133 n d).
      {
        intros xs.
        induction xs as [|x xs IH]; intros ys n d Hlen.
        - destruct ys as [|y ys]; [simpl; lia|discriminate].
        - destruct ys as [|y ys]; [discriminate|].
          simpl in Hlen.
          inversion Hlen as [Htl].
          simpl.
          rewrite IH by exact Htl.
          lia.
      }
      assert
        (Hnums_step :
           firstn (Z.to_nat (i + 1)) nums =
           firstn (Z.to_nat i) nums ++ Znth i nums 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) nums) with (sublist 0 (i + 1) nums).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) nums) with (sublist 0 i nums).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i nums) by lia.
        rewrite (sublist_single 0 i nums) by lia.
        reflexivity.
      }
      assert
        (Hdens_step :
           firstn (Z.to_nat (i + 1)) dens =
           firstn (Z.to_nat i) dens ++ Znth i dens 0 :: nil).
      {
        replace (firstn (Z.to_nat (i + 1)) dens) with (sublist 0 (i + 1) dens).
        2: { unfold sublist; simpl; reflexivity. }
        replace (firstn (Z.to_nat i) dens) with (sublist 0 i dens).
        2: { unfold sublist; simpl; reflexivity. }
        rewrite (sublist_split 0 (i + 1) i dens) by lia.
        rewrite (sublist_single 0 i dens) by lia.
        reflexivity.
      }
      assert
        (Hlen_prefix :
           length (firstn (Z.to_nat i) nums) =
           length (firstn (Z.to_nat i) dens)).
      {
        rewrite !length_firstn.
        assert (Hnums_len : length nums = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH5. lia. }
        assert (Hdens_len : length dens = Z.to_nat size_pre).
        { rewrite Zlength_correct in PreH6. lia. }
        rewrite Hnums_len, Hdens_len.
        assert (Hi_nat : (Z.to_nat i <= Z.to_nat size_pre)%nat).
        { apply Nat2Z.inj_le. rewrite !Z2Nat.id by lia. lia. }
        rewrite !Nat.min_l by exact Hi_nat.
        reflexivity.
      }
      rewrite Hnums_step, Hdens_step.
      rewrite Happ by exact Hlen_prefix.
      unfold ceil_ratio_133.
      assert (Hltb : (0 <? ((Znth i nums 0) % (Znth i dens 0))) = false).
      { apply Z.ltb_ge; lia. }
      rewrite Hltb.
      reflexivity.
Qed.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hi : i = size_pre) by lia.
    subst i.
    unfold problem_133_spec_z.
    unfold problem_133_prefix_z in PreH9.
    rewrite firstn_all2 in PreH9.
    2: { rewrite Zlength_correct in PreH4. lia. }
    rewrite firstn_all2 in PreH9.
    2: { rewrite Zlength_correct in PreH5. lia. }
    exact PreH9.
Qed.

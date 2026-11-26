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
From SimpleC.EE.CAV.verify_20260718_05055829462_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.CAV.verify_20260718_05055829462_p133_sum_squares Require Import p133_sum_squares_proof_auto.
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
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [Hdpos _].
  split_pures.
  - dump_pre_spatial. right. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  pre_process.
  unfold problem_133_pre_z in PreH6.
  destruct PreH6 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [Hdpos _].
  split_pures.
  - dump_pre_spatial. right. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  pre_process.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [Hzrange _].
  unfold ceil_ratio_133 in Hzrange.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hzrange.
  2: { symmetry. apply Z.ltb_lt. lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  pre_process.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hnext_bound].
  assert (Hpref_len : Zlength (sublist 0 i nums) = Zlength (sublist 0 i dens)).
  {
    repeat rewrite Zlength_correct.
    rewrite !sublist_length by lia.
    lia.
  }
  assert (Hstep_pos :
    sum + ((((Znth i nums 0) ÷ (Znth i dens 0)) + 1) * (((Znth i nums 0) ÷ (Znth i dens 0)) + 1)) =
    sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)).
  {
    rewrite PreH10.
    replace (sublist 0 (i + 1) nums) with (sublist 0 i nums ++ Znth i nums 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      reflexivity.
    }
    replace (sublist 0 (i + 1) dens) with (sublist 0 i dens ++ Znth i dens 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      reflexivity.
    }
    assert (Happend :
      forall xs ys x y,
        Zlength xs = Zlength ys ->
        sum_squares_ratio_133 (xs ++ x :: nil) (ys ++ y :: nil) =
        sum_squares_ratio_133 xs ys + ceil_ratio_133 x y * ceil_ratio_133 x y).
    {
      intros xs.
      induction xs as [|a xs IH]; intros ys x y Hlen.
      - destruct ys as [|b ys].
        + simpl. ring.
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength ys)) with (Zlength ys + 1) in Hlen by lia.
          pose proof (Zlength_nonneg ys) as Hyslen.
          assert (Hcontra : (0 : Z) <> Zlength ys + 1) by lia.
          contradiction.
      - destruct ys as [|b ys].
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength xs)) with (Zlength xs + 1) in Hlen by lia.
          pose proof (Zlength_nonneg xs) as Hxslen.
          assert (Hcontra : Zlength xs + 1 <> (0 : Z)) by lia.
          contradiction.
        + rewrite !Zlength_cons in Hlen.
          simpl.
          rewrite IH by lia.
          ring.
    }
    rewrite Happend by exact Hpref_len.
    unfold ceil_ratio_133.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true.
    2: { symmetry. apply Z.ltb_lt. lia. }
    reflexivity.
  }
  assert (Hnext_bound' :
    INT_MIN <= sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens) <= INT_MAX).
  {
    unfold sublist.
    simpl.
    exact Hnext_bound.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite Hstep_pos.
    lia.
  - dump_pre_spatial.
    rewrite Hstep_pos.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  pre_process.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [Hsqr _].
  unfold ceil_ratio_133 in Hsqr.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true in Hsqr.
  2: { symmetry. apply Z.ltb_lt. lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  pre_process.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hnext_bound].
  assert (Hpref_len : Zlength (sublist 0 i nums) = Zlength (sublist 0 i dens)).
  {
    repeat rewrite Zlength_correct.
    rewrite !sublist_length by lia.
    lia.
  }
  assert (Hstep_nonpos :
    sum + (((Znth i nums 0) ÷ (Znth i dens 0)) * ((Znth i nums 0) ÷ (Znth i dens 0))) =
    sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)).
  {
    rewrite PreH10.
    replace (sublist 0 (i + 1) nums) with (sublist 0 i nums ++ Znth i nums 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      reflexivity.
    }
    replace (sublist 0 (i + 1) dens) with (sublist 0 i dens ++ Znth i dens 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      reflexivity.
    }
    assert (Happend :
      forall xs ys x y,
        Zlength xs = Zlength ys ->
        sum_squares_ratio_133 (xs ++ x :: nil) (ys ++ y :: nil) =
        sum_squares_ratio_133 xs ys + ceil_ratio_133 x y * ceil_ratio_133 x y).
    {
      intros xs.
      induction xs as [|a xs IH]; intros ys x y Hlen.
      - destruct ys as [|b ys].
        + simpl. ring.
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength ys)) with (Zlength ys + 1) in Hlen by lia.
          pose proof (Zlength_nonneg ys) as Hyslen.
          assert (Hcontra : (0 : Z) <> Zlength ys + 1) by lia.
          contradiction.
      - destruct ys as [|b ys].
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength xs)) with (Zlength xs + 1) in Hlen by lia.
          pose proof (Zlength_nonneg xs) as Hxslen.
          assert (Hcontra : Zlength xs + 1 <> (0 : Z)) by lia.
          contradiction.
        + rewrite !Zlength_cons in Hlen.
          simpl.
          rewrite IH by lia.
          ring.
    }
    rewrite Happend by exact Hpref_len.
    unfold ceil_ratio_133.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with false.
    2: { symmetry. apply Z.ltb_ge. lia. }
    reflexivity.
  }
  assert (Hnext_bound' :
    INT_MIN <= sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens) <= INT_MAX).
  {
    unfold sublist.
    simpl.
    exact Hnext_bound.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite Hstep_nonpos.
    lia.
  - dump_pre_spatial.
    rewrite Hstep_nonpos.
    lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  pre_process.
  unfold problem_133_pre_z in PreH7.
  destruct PreH7 as [_ Hpre].
  specialize (Hpre i).
  assert (Hidx : 0 <= i < Zlength nums) by lia.
  specialize (Hpre Hidx).
  cbn zeta in Hpre.
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [_ Hpre].
  destruct Hpre as [Hsqr _].
  unfold ceil_ratio_133 in Hsqr.
  replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with false in Hsqr.
  2: { symmetry. apply Z.ltb_ge. lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hpref_len : Zlength (sublist 0 i nums) = Zlength (sublist 0 i dens)).
  {
    repeat rewrite Zlength_correct.
    rewrite !sublist_length by lia.
    lia.
  }
  assert (Hstep_pos :
    sum + ((((Znth i nums 0) ÷ (Znth i dens 0)) + 1) * (((Znth i nums 0) ÷ (Znth i dens 0)) + 1)) =
    sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)).
  {
    rewrite PreH10.
    replace (sublist 0 (i + 1) nums) with (sublist 0 i nums ++ Znth i nums 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      reflexivity.
    }
    replace (sublist 0 (i + 1) dens) with (sublist 0 i dens ++ Znth i dens 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      reflexivity.
    }
    assert (Happend :
      forall xs ys x y,
        Zlength xs = Zlength ys ->
        sum_squares_ratio_133 (xs ++ x :: nil) (ys ++ y :: nil) =
        sum_squares_ratio_133 xs ys + ceil_ratio_133 x y * ceil_ratio_133 x y).
    {
      intros xs.
      induction xs as [|a xs IH]; intros ys x y Hlen.
      - destruct ys as [|b ys].
        + simpl. ring.
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength ys)) with (Zlength ys + 1) in Hlen by lia.
          pose proof (Zlength_nonneg ys) as Hyslen.
          assert (Hcontra : (0 : Z) <> Zlength ys + 1) by lia.
          contradiction.
      - destruct ys as [|b ys].
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength xs)) with (Zlength xs + 1) in Hlen by lia.
          pose proof (Zlength_nonneg xs) as Hxslen.
          assert (Hcontra : Zlength xs + 1 <> (0 : Z)) by lia.
          contradiction.
        + rewrite !Zlength_cons in Hlen.
          simpl.
          rewrite IH by lia.
          ring.
    }
    rewrite Happend by exact Hpref_len.
    unfold ceil_ratio_133.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with true.
    2: { symmetry. apply Z.ltb_lt. lia. }
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hstep_pos.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hpref_len : Zlength (sublist 0 i nums) = Zlength (sublist 0 i dens)).
  {
    repeat rewrite Zlength_correct.
    rewrite !sublist_length by lia.
    lia.
  }
  assert (Hstep_nonpos :
    sum + (((Znth i nums 0) ÷ (Znth i dens 0)) * ((Znth i nums 0) ÷ (Znth i dens 0))) =
    sum_squares_ratio_133 (sublist 0 (i + 1) nums) (sublist 0 (i + 1) dens)).
  {
    rewrite PreH10.
    replace (sublist 0 (i + 1) nums) with (sublist 0 i nums ++ Znth i nums 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i nums) by lia.
      rewrite (sublist_single 0 i nums) by lia.
      reflexivity.
    }
    replace (sublist 0 (i + 1) dens) with (sublist 0 i dens ++ Znth i dens 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i dens) by lia.
      rewrite (sublist_single 0 i dens) by lia.
      reflexivity.
    }
    assert (Happend :
      forall xs ys x y,
        Zlength xs = Zlength ys ->
        sum_squares_ratio_133 (xs ++ x :: nil) (ys ++ y :: nil) =
        sum_squares_ratio_133 xs ys + ceil_ratio_133 x y * ceil_ratio_133 x y).
    {
      intros xs.
      induction xs as [|a xs IH]; intros ys x y Hlen.
      - destruct ys as [|b ys].
        + simpl. ring.
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength ys)) with (Zlength ys + 1) in Hlen by lia.
          pose proof (Zlength_nonneg ys) as Hyslen.
          assert (Hcontra : (0 : Z) <> Zlength ys + 1) by lia.
          contradiction.
      - destruct ys as [|b ys].
        + rewrite Zlength_cons in Hlen. simpl in Hlen.
          replace (Z.succ (Zlength xs)) with (Zlength xs + 1) in Hlen by lia.
          pose proof (Zlength_nonneg xs) as Hxslen.
          assert (Hcontra : Zlength xs + 1 <> (0 : Z)) by lia.
          contradiction.
        + rewrite !Zlength_cons in Hlen.
          simpl.
          rewrite IH by lia.
          ring.
    }
    rewrite Happend by exact Hpref_len.
    unfold ceil_ratio_133.
    replace (0 <? ((Znth i nums 0) % (Znth i dens 0))) with false.
    2: { symmetry. apply Z.ltb_ge. lia. }
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hstep_nonpos.
Qed.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - dump_pre_spatial.
    unfold problem_133_spec_z.
    assert (Hi : i = size_pre) by lia.
    subst i.
    assert (Hlen_nums : length nums = Z.to_nat size_pre).
    {
      pose proof (f_equal Z.to_nat PreH4) as Htmp.
      rewrite Zlength_correct in Htmp.
      rewrite Nat2Z.id in Htmp.
      exact Htmp.
    }
    assert (Hlen_dens : length dens = Z.to_nat size_pre).
    {
      pose proof (f_equal Z.to_nat PreH5) as Htmp.
      rewrite Zlength_correct in Htmp.
      rewrite Nat2Z.id in Htmp.
      exact Htmp.
    }
    rewrite PreH9.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by (rewrite Hlen_nums; lia).
    rewrite firstn_all2 by (rewrite Hlen_dens; lia).
    reflexivity.
Qed.

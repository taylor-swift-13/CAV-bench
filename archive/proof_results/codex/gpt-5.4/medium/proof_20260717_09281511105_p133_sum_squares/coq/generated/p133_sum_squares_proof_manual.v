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
From SimpleC.EE.CAV.proof_20260717_09281511105_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.CAV.proof_20260717_09281511105_p133_sum_squares Require Import p133_sum_squares_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3_split_goal_1 : sum_squares_safety_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_3_split_goal_2 : sum_squares_safety_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  unfold sum_squares_safety_wit_3.
  left.
  intros.
  entailer!.
  - destruct PreH13 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [Hd _].
    lia.
  - destruct PreH13 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [Hd _].
    right; lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_4_split_goal_1 : sum_squares_safety_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_4_split_goal_2 : sum_squares_safety_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  unfold sum_squares_safety_wit_4.
  left.
  intros.
  entailer!.
  - destruct PreH13 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [Hd _].
    lia.
  - destruct PreH13 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [Hd _].
    right; lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_6_split_goal_1 : sum_squares_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_6_split_goal_2 : sum_squares_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  unfold sum_squares_safety_wit_6.
  left.
  intros.
  entailer!.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [Hq [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [_ [Hz _]]].
    unfold ceil_ratio_133 in Hz.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_8_split_goal_1 : sum_squares_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_8_split_goal_2 : sum_squares_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  unfold sum_squares_safety_wit_8.
  left.
  intros.
  entailer!.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [_ [_ Hsum]]].
    unfold problem_133_prefix_z in PreH9.
    assert (Hnums :
      firstn (Z.to_nat (i + 1)) nums =
      firstn (Z.to_nat i) nums ++ (Znth i nums 0 :: nil)).
    {
      assert (Hsplit :
        nums =
        firstn (Z.to_nat i) nums ++
        Znth i nums 0 :: skipn (S (Z.to_nat i)) nums).
      { apply list_split_nth. rewrite Zlength_correct in PreH12. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) nums))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    assert (Hdens :
      firstn (Z.to_nat (i + 1)) dens =
      firstn (Z.to_nat i) dens ++ (Znth i dens 0 :: nil)).
    {
      assert (Hsplit :
        dens =
        firstn (Z.to_nat i) dens ++
        Znth i dens 0 :: skipn (S (Z.to_nat i)) dens).
      { apply list_split_nth. rewrite Zlength_correct in PreH13. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) dens))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    rewrite Hnums, Hdens in Hsum.
    simpl in Hsum.
    rewrite <- PreH9 in Hsum.
    unfold ceil_ratio_133 in Hsum.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [_ [_ Hsum]]].
    unfold problem_133_prefix_z in PreH9.
    assert (Hnums :
      firstn (Z.to_nat (i + 1)) nums =
      firstn (Z.to_nat i) nums ++ (Znth i nums 0 :: nil)).
    {
      assert (Hsplit :
        nums =
        firstn (Z.to_nat i) nums ++
        Znth i nums 0 :: skipn (S (Z.to_nat i)) nums).
      { apply list_split_nth. rewrite Zlength_correct in PreH12. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) nums))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    assert (Hdens :
      firstn (Z.to_nat (i + 1)) dens =
      firstn (Z.to_nat i) dens ++ (Znth i dens 0 :: nil)).
    {
      assert (Hsplit :
        dens =
        firstn (Z.to_nat i) dens ++
        Znth i dens 0 :: skipn (S (Z.to_nat i)) dens).
      { apply list_split_nth. rewrite Zlength_correct in PreH13. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) dens))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    rewrite Hnums, Hdens in Hsum.
    simpl in Hsum.
    rewrite <- PreH9 in Hsum.
    unfold ceil_ratio_133 in Hsum.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_9_split_goal_1 : sum_squares_safety_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_9_split_goal_2 : sum_squares_safety_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  unfold sum_squares_safety_wit_9.
  left.
  intros.
  entailer!.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [[_ Hz] _]].
    unfold ceil_ratio_133 in Hz.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [[_ Hz] _]].
    unfold ceil_ratio_133 in Hz.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_10_split_goal_1 : sum_squares_safety_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_10_split_goal_2 : sum_squares_safety_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  unfold sum_squares_safety_wit_10.
  left.
  intros.
  entailer!.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [_ [_ Hsum]]].
    unfold problem_133_prefix_z in PreH9.
    assert (Hnums :
      firstn (Z.to_nat (i + 1)) nums =
      firstn (Z.to_nat i) nums ++ (Znth i nums 0 :: nil)).
    {
      assert (Hsplit :
        nums =
        firstn (Z.to_nat i) nums ++
        Znth i nums 0 :: skipn (S (Z.to_nat i)) nums).
      { apply list_split_nth. rewrite Zlength_correct in PreH12. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) nums))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    assert (Hdens :
      firstn (Z.to_nat (i + 1)) dens =
      firstn (Z.to_nat i) dens ++ (Znth i dens 0 :: nil)).
    {
      assert (Hsplit :
        dens =
        firstn (Z.to_nat i) dens ++
        Znth i dens 0 :: skipn (S (Z.to_nat i)) dens).
      { apply list_split_nth. rewrite Zlength_correct in PreH13. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) dens))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    rewrite Hnums, Hdens in Hsum.
    simpl in Hsum.
    rewrite <- PreH9 in Hsum.
    unfold ceil_ratio_133 in Hsum.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [_ [_ Hsum]]].
    unfold problem_133_prefix_z in PreH9.
    assert (Hnums :
      firstn (Z.to_nat (i + 1)) nums =
      firstn (Z.to_nat i) nums ++ (Znth i nums 0 :: nil)).
    {
      assert (Hsplit :
        nums =
        firstn (Z.to_nat i) nums ++
        Znth i nums 0 :: skipn (S (Z.to_nat i)) nums).
      { apply list_split_nth. rewrite Zlength_correct in PreH12. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) nums))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    assert (Hdens :
      firstn (Z.to_nat (i + 1)) dens =
      firstn (Z.to_nat i) dens ++ (Znth i dens 0 :: nil)).
    {
      assert (Hsplit :
        dens =
        firstn (Z.to_nat i) dens ++
        Znth i dens 0 :: skipn (S (Z.to_nat i)) dens).
      { apply list_split_nth. rewrite Zlength_correct in PreH13. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) dens))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    rewrite Hnums, Hdens in Hsum.
    simpl in Hsum.
    rewrite <- PreH9 in Hsum.
    unfold ceil_ratio_133 in Hsum.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
Qed.

Lemma proof_of_sum_squares_safety_wit_11_split_goal_1 : sum_squares_safety_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_11_split_goal_2 : sum_squares_safety_wit_11_split_goal_2.
Proof. Abort.

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  unfold sum_squares_safety_wit_11.
  left.
  intros.
  entailer!.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [[_ Hz] _]].
    unfold ceil_ratio_133 in Hz.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
  - destruct PreH14 as [_ Hpre].
    specialize (Hpre i).
    assert (0 <= i < Zlength nums) by lia.
    specialize (Hpre H).
    destruct Hpre as [_ [[_ Hz] _]].
    unfold ceil_ratio_133 in Hz.
    destruct (Z.ltb_spec 0 (Z.rem (Znth i nums 0) (Znth i dens 0))); lia.
Qed.

Lemma proof_of_sum_squares_entail_wit_1_split_goal_1 : sum_squares_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  unfold sum_squares_entail_wit_1.
  left.
  intros.
  Exists.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_133_prefix_z.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_1_split_goal_1 : sum_squares_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  unfold sum_squares_entail_wit_2_1.
  left.
  intros.
  Exists.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_133_prefix_z in *.
    assert (Hnums :
      firstn (Z.to_nat (i + 1)) nums =
      firstn (Z.to_nat i) nums ++ (Znth i nums 0 :: nil)).
    {
      assert (Hsplit :
        nums =
        firstn (Z.to_nat i) nums ++
        Znth i nums 0 :: skipn (S (Z.to_nat i)) nums).
      { apply list_split_nth. rewrite Zlength_correct in PreH12. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) nums))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    assert (Hdens :
      firstn (Z.to_nat (i + 1)) dens =
      firstn (Z.to_nat i) dens ++ (Znth i dens 0 :: nil)).
    {
      assert (Hsplit :
        dens =
        firstn (Z.to_nat i) dens ++
        Znth i dens 0 :: skipn (S (Z.to_nat i)) dens).
      { apply list_split_nth. rewrite Zlength_correct in PreH13. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) dens))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    rewrite Hnums, Hdens.
    simpl.
    rewrite <- PreH9.
    reflexivity.
Qed.

Lemma proof_of_sum_squares_entail_wit_2_2_split_goal_1 : sum_squares_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  unfold sum_squares_entail_wit_2_2.
  left.
  intros.
  Exists.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_133_prefix_z in *.
    assert (Hnums :
      firstn (Z.to_nat (i + 1)) nums =
      firstn (Z.to_nat i) nums ++ (Znth i nums 0 :: nil)).
    {
      assert (Hsplit :
        nums =
        firstn (Z.to_nat i) nums ++
        Znth i nums 0 :: skipn (S (Z.to_nat i)) nums).
      { apply list_split_nth. rewrite Zlength_correct in PreH12. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) nums))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    assert (Hdens :
      firstn (Z.to_nat (i + 1)) dens =
      firstn (Z.to_nat i) dens ++ (Znth i dens 0 :: nil)).
    {
      assert (Hsplit :
        dens =
        firstn (Z.to_nat i) dens ++
        Znth i dens 0 :: skipn (S (Z.to_nat i)) dens).
      { apply list_split_nth. rewrite Zlength_correct in PreH13. lia. }
      rewrite Hsplit at 1.
      rewrite Z2Nat.inj_add by lia.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite firstn_length; lia).
      simpl.
      replace (Z.to_nat i + 1 - length (firstn (Z.to_nat i) dens))%nat with 1%nat
        by (rewrite firstn_length; lia).
      reflexivity.
    }
    rewrite Hnums, Hdens.
    simpl.
    rewrite <- PreH9.
    reflexivity.
Qed.

Lemma proof_of_sum_squares_return_wit_1_split_goal_1 : sum_squares_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  unfold sum_squares_return_wit_1.
  left.
  intros.
  Exists.
  split_pure_spatial.
  - cancel (IntArray.full numerators_pre size_pre nums).
    cancel (IntArray.full denominators_pre size_pre dens).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_133_spec_z, problem_133_prefix_z in *.
    assert (Hi : i = size_pre) by lia.
    subst i.
    rewrite firstn_all2 in PreH8.
    2: rewrite Zlength_correct in PreH11; lia.
    rewrite firstn_all2 in PreH8.
    2: rewrite Zlength_correct in PreH12; lia.
    exact PreH8.
Qed.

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
From SimpleC.EE.CAV.verify_20260627_23473813099_p114_minSubArraySum Require Import p114_minSubArraySum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p114_minSubArraySum.
Local Open Scope sac.

Lemma proof_of_p114_minSubArraySum_safety_wit_5 : p114_minSubArraySum_safety_wit_5.
Proof.
  pre_process.
  unfold kadane_int64_range in H5.
  destruct H5 as [_ [Hrange _]].
  specialize (Hrange i).
  split_pures; dump_pre_spatial; rewrite H8; apply Hrange; lia.
Qed. 

Lemma proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Proof.
  pre_process.
  assert (Hidx : 0 <= 0 < Zlength nums_l) by lia.
  assert (Hsingle : sublist 0 1 nums_l = (Znth 0 nums_l 0 :: nil)).
  { replace 1 with (0 + 1) by lia.
    apply sublist_single; lia. }
  split_pure_spatial.
  - cancel (long_array_strategy_goal.LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; unfold min_suffix_prefix; simpl; reflexivity.
    + dump_pre_spatial; unfold min_subarray_prefix; simpl; reflexivity.
    + dump_pre_spatial.
      rewrite Hsingle.
      unfold suffix_min_spec.
      split.
      * exists (Znth 0 nums_l 0 :: nil), nil.
        split; [discriminate | split; [reflexivity | unfold zsum_114; simpl; lia]].
      * intros suffix prefix Hne Heq.
        destruct prefix as [| p ps].
        -- simpl in Heq.
           subst suffix.
           unfold zsum_114; simpl; lia.
        -- destruct suffix as [| s ss]; [contradiction |].
           simpl in Heq.
           inversion Heq; subst.
           destruct ps; discriminate.
    + dump_pre_spatial.
      rewrite Hsingle.
      unfold subarray_min_spec_114.
      split.
      * exists (Znth 0 nums_l 0 :: nil).
        split; [discriminate |].
        split.
        -- exists nil, nil; reflexivity.
        -- unfold zsum_114; simpl; lia.
      * intros sub_array Hne [prefix [suffix Heq]].
        destruct prefix as [| p ps].
        -- simpl in Heq.
           destruct sub_array as [| a rest]; [contradiction |].
           simpl in Heq.
           destruct rest as [| b bs].
           ++ inversion Heq; subst.
              unfold zsum_114; simpl; lia.
           ++ inversion Heq; subst; discriminate.
        -- destruct sub_array as [| a rest]; [contradiction |].
           simpl in Heq.
           inversion Heq; subst.
           destruct ps; discriminate.
Qed. 

Lemma proof_of_p114_minSubArraySum_entail_wit_2_1 : p114_minSubArraySum_entail_wit_2_1.
Proof.
  pre_process.
  set (x := Znth i nums_l 0) in *.
  assert (Hidx : 0 <= i < Zlength nums_l) by lia.
  assert (Hsnoc : sublist 0 (i + 1) nums_l = sublist 0 i nums_l ++ x :: nil).
  { subst x.
    rewrite (sublist_split 0 (i + 1) i nums_l) by lia.
    rewrite (sublist_single 0 i nums_l) by lia.
    reflexivity. }
  assert (Hrec : current + x = min_suffix_prefix (i + 1) nums_l).
  { subst x.
    unfold min_suffix_prefix in *.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    destruct (Z.to_nat i) as [| n] eqn:Hnat.
    - pose proof (Z2Nat.id i ltac:(lia)) as Hid.
      rewrite Hnat in Hid; simpl in Hid; lia.
    - simpl.
      change (current + Znth i nums_l 0 =
              (if min_suffix_prefix_nat (S n) nums_l <? 0
               then min_suffix_prefix_nat (S n) nums_l +
                    Znth (Z.pos (Pos.of_succ_nat n)) nums_l 0
               else Znth (Z.pos (Pos.of_succ_nat n)) nums_l 0)).
      replace (Z.pos (Pos.of_succ_nat n)) with i by
        (change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n));
         symmetry; rewrite <- Hnat; apply Z2Nat.id; lia).
      destruct (min_suffix_prefix_nat (S n) nums_l <? 0) eqn:E.
      + rewrite H8; reflexivity.
      + apply Z.ltb_ge in E; lia. }
  split_pure_spatial.
  - cancel (long_array_strategy_goal.LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact Hrec.
    + dump_pre_spatial; exact H9.
    + dump_pre_spatial.
      rewrite Hsnoc.
      destruct H10 as [[old_suffix [old_prefix [Hold_ne [Hold_eq Hold_sum]]]] Hold_min].
      unfold suffix_min_spec.
      split.
      * exists (old_suffix ++ x :: nil), old_prefix.
        split.
        -- destruct old_suffix; discriminate.
        -- split.
           ++ rewrite Hold_eq.
              rewrite app_assoc.
              reflexivity.
           ++ unfold zsum_114 in *.
              rewrite fold_left_app.
              simpl.
              lia.
      * intros suffix prefix Hne Heq.
        destruct (@exists_last Z suffix Hne) as [suffix0 [last Hsuffix]].
        subst suffix.
        rewrite app_assoc in Heq.
        apply app_inj_tail in Heq as [Hpre Hlast].
        subst last.
        destruct suffix0 as [| a rest].
        -- unfold zsum_114; simpl; lia.
        -- assert (Hmin_old : current <= zsum_114 (a :: rest)).
           { apply (Hold_min (a :: rest) prefix); [discriminate | exact Hpre]. }
           unfold zsum_114.
           rewrite fold_left_app.
           simpl.
           fold (zsum_114 (a :: rest)).
           lia.
    + dump_pre_spatial; exact H11.
Qed. 

Lemma proof_of_p114_minSubArraySum_entail_wit_2_2 : p114_minSubArraySum_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p114_minSubArraySum_entail_wit_3_1 : p114_minSubArraySum_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_p114_minSubArraySum_entail_wit_3_2 : p114_minSubArraySum_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Proof. Admitted. 

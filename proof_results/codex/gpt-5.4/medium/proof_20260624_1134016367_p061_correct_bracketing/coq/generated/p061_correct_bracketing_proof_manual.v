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
From SimpleC.EE.CAV.proof_20260624_1134016367_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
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
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
    cancel (((&("n"))) # Int |-> len).
  - entailer!.
    unfold paren_nonnegative_prefix.
    intros k Hk.
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
  - exfalso.
    unfold problem_61_pre in H7.
    rewrite Forall_forall in H7.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite H5. lia. }
    assert (Hnth : nth (Z.to_nat i) l 0 = Znth i (app l (0 :: nil)) 0).
    { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
    pose proof (H7 (nth (Z.to_nat i) l 0) (nth_In l 0 HiNat)) as Hchar.
    rewrite Hnth in Hchar.
    destruct Hchar as [Hchar | Hchar].
    + apply H1. exact Hchar.
    + apply H0. exact Hchar.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
  - assert (HiNat : (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite H5. lia. }
    assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0)).
    {
      unfold paren_level_upto.
      rewrite Z2Nat.inj_add by lia.
      rewrite Nat.add_1_r.
      simpl.
      rewrite Z2Nat.id by lia.
      reflexivity.
    }
    unfold Znth in H0.
    rewrite app_nth1 in H0 by exact HiNat.
    assert (Hz : Znth i l 0 = 41).
    { unfold Znth. exact H0. }
    entailer!.
    + unfold paren_nonnegative_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H13. lia.
      * assert (k = i) by lia.
        subst k.
        rewrite Hstep, <- H12, Hz.
        unfold paren_delta.
        vm_compute.
        lia.
    + rewrite Hstep, <- H12, Hz.
      unfold paren_delta.
      vm_compute.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
  - assert (HiNat : (Z.to_nat i < length l)%nat).
    { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite H5. lia. }
    assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0)).
    {
      unfold paren_level_upto.
      rewrite Z2Nat.inj_add by lia.
      rewrite Nat.add_1_r.
      simpl.
      rewrite Z2Nat.id by lia.
      reflexivity.
    }
    unfold Znth in H0.
    rewrite app_nth1 in H0 by exact HiNat.
    assert (Hz : Znth i l 0 = 40).
    { unfold Znth. exact H0. }
    entailer!.
    + unfold paren_nonnegative_prefix.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H13. lia.
      * assert (k = i) by lia.
        subst k.
        rewrite Hstep, <- H12, Hz.
        unfold paren_delta.
        vm_compute.
        lia.
    + rewrite Hstep, <- H12, Hz.
      unfold paren_delta.
      vm_compute.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
  - split.
    + intros k Hk.
      match goal with
      | Hpre : problem_61_pre l,
        Hlen : Zlength l = len |- _ =>
          unfold problem_61_pre in Hpre;
          rewrite Forall_forall in Hpre;
          assert (Hklen : k < Zlength l) by (rewrite Hlen; lia);
          assert (HkNat : (Z.to_nat k < length l)%nat) by
            (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia);
          assert (Hnth : nth (Z.to_nat k) l 0 = Znth k l 0) by
            (unfold Znth; rewrite Z2Nat.id by lia; reflexivity);
          pose proof (Hpre (nth (Z.to_nat k) l 0) (nth_In l 0 HkNat)) as Hc;
          rewrite Hnth in Hc;
          destruct Hc as [Hc | Hc];
          lia
      end.
    + unfold problem_61_spec, bool_of, paren_balanced.
      rewrite Z.eqb_refl.
      split.
      * intros _.
        match goal with
        | Hige : i >= len,
          Hile : i <= len,
          Hlvl0 : level = 0,
          Hlvl : level = paren_level_upto i l,
          Hpref : paren_nonnegative_prefix i l |- _ =>
            assert (Hi : i = len) by lia;
            subst i;
            split.
            -- rewrite <- Hlvl. exact Hlvl0.
            -- exact Hpref
        end.
      * intros _.
        reflexivity.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
  - split.
    + intros k Hk.
      match goal with
      | Hpre : problem_61_pre l,
        Hlen : Zlength l = len |- _ =>
          unfold problem_61_pre in Hpre;
          rewrite Forall_forall in Hpre;
          assert (Hklen : k < Zlength l) by (rewrite Hlen; lia);
          assert (HkNat : (Z.to_nat k < length l)%nat) by
            (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia);
          assert (Hnth : nth (Z.to_nat k) l 0 = Znth k l 0) by
            (unfold Znth; rewrite Z2Nat.id by lia; reflexivity);
          pose proof (Hpre (nth (Z.to_nat k) l 0) (nth_In l 0 HkNat)) as Hc;
          rewrite Hnth in Hc;
          destruct Hc as [Hc | Hc];
          lia
      end.
    + unfold problem_61_spec, bool_of, paren_balanced.
      change ((0 =? 1) = true <-> _) with (False <-> _).
      split.
      * intros Hfalse.
        discriminate.
      * intros Hbal.
        destruct Hbal as [Hbal _].
        match goal with
        | Hige : i >= len,
          Hile : i <= len,
          Hneq : level <> 0,
          Hlvl : level = paren_level_upto i l |- _ =>
            assert (Hi : i = len) by lia;
            subst i;
            apply Hneq.
            rewrite Hlvl.
            exact Hbal
        end.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (0 :: nil))).
  - split.
    + intros k Hk.
      match goal with
      | Hpre : problem_61_pre l,
        Hlen : Zlength l = len |- _ =>
          unfold problem_61_pre in Hpre;
          rewrite Forall_forall in Hpre;
          assert (Hklen : k < Zlength l) by (rewrite Hlen; lia);
          assert (HkNat : (Z.to_nat k < length l)%nat) by
            (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia);
          assert (Hnth : nth (Z.to_nat k) l 0 = Znth k l 0) by
            (unfold Znth; rewrite Z2Nat.id by lia; reflexivity);
          pose proof (Hpre (nth (Z.to_nat k) l 0) (nth_In l 0 HkNat)) as Hc;
          rewrite Hnth in Hc;
          destruct Hc as [Hc | Hc];
          lia
      end.
    + unfold problem_61_spec, bool_of, paren_balanced.
      change ((0 =? 1) = true <-> _) with (False <-> _).
      split.
      * intros Hfalse.
        discriminate.
      * intros Hbal.
        destruct Hbal as [_ Hbal].
        match goal with
        | Hlvl : level = paren_level_upto i l,
          Hchar : Znth i (app l (0 :: nil)) 0 = 41,
          Hlen : Zlength l = len,
          Hi0 : 0 <= i,
          Hilen : i < len,
          Hneg : level - 1 < 0 |- _ =>
            assert (HiNat : (Z.to_nat i < length l)%nat) by
              (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; rewrite Hlen; lia);
            assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0)).
            {
              unfold paren_level_upto.
              rewrite Z2Nat.inj_add by lia.
              rewrite Nat.add_1_r.
              simpl.
              rewrite Z2Nat.id by lia.
              reflexivity.
            }
            pose proof (Hbal i) as Hprefi;
            assert (0 <= i < len) by lia;
            rewrite <- Hlen in H.
            specialize (Hprefi H).
            rewrite Hstep, Hlvl in Hprefi.
            unfold Znth in Hchar.
            rewrite app_nth1 in Hchar by exact HiNat.
            unfold paren_delta in Hprefi.
            rewrite Hchar, Z.eqb_refl in Hprefi.
            lia
        end.
Qed.

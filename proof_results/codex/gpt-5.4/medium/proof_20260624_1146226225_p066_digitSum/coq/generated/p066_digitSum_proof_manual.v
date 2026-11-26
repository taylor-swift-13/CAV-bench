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
From SimpleC.EE.CAV.proof_20260624_1146226225_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hrange : digit_sum_int_range l,
      Hsum : sum = sum_upper_upto i l,
      Hlen : Zlength l = len,
      Hlt : i < len |- _ =>
        pose proof (Hrange i) as Hi;
        assert (Hile : 0 <= i) by lia;
        assert (Hilt : i < Zlength l) by (rewrite Hlen; lia);
        specialize (Hi Hile Hilt);
        destruct Hi as [_ Hi];
        rewrite Hsum in Hi;
        assert (HiNat : (Z.to_nat i < length l)%nat).
        { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite Hlen. lia. }
        assert (Hz :
          Znth i (app l (0 :: nil)) 0 = Znth i l 0).
        { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
        rewrite Hz.
        exact (proj2 Hi)
    end.
  - dump_pre_spatial.
    match goal with
    | Hrange : digit_sum_int_range l,
      Hsum : sum = sum_upper_upto i l,
      Hlen : Zlength l = len,
      Hlt : i < len |- _ =>
        pose proof (Hrange i) as Hi;
        assert (Hile : 0 <= i) by lia;
        assert (Hilt : i < Zlength l) by (rewrite Hlen; lia);
        specialize (Hi Hile Hilt);
        destruct Hi as [_ Hi];
        rewrite Hsum in Hi;
        assert (HiNat : (Z.to_nat i < length l)%nat).
        { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite Hlen. lia. }
        assert (Hz :
          Znth i (app l (0 :: nil)) 0 = Znth i l 0).
        { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
        rewrite Hz.
        exact (proj1 Hi)
    end.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
    cancel (((&("n"))) # Int |-> len).
  - repeat split; auto; try lia.
    unfold sum_upper_upto.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - assert (Happ : forall l1 l2,
        sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2).
    {
      intros l1 l2.
      induction l1 as [|a l1 IH]; simpl.
      - lia.
      - rewrite IH.
        destruct (is_upper a); lia.
    }
    match goal with
    | Hle90 : Znth i (app l (0 :: nil)) 0 <= 90,
      Hge65 : Znth i (app l (0 :: nil)) 0 >= 65,
      Hlen : Zlength l = len,
      Hlt : i < len,
      Hsum : sum = sum_upper_upto i l |- _ =>
        assert (HiNat : (Z.to_nat i < length l)%nat).
        { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite Hlen. lia. }
        assert (Hnth :
          nth (Z.to_nat i) l 0 = Znth i (app l (0 :: nil)) 0).
        { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
        repeat split; auto; try lia;
        rewrite Hsum;
        unfold sum_upper_upto;
        rewrite Z2Nat.inj_add by lia;
        rewrite firstn_S by exact HiNat;
        rewrite Happ;
        simpl;
        rewrite Hnth;
        assert (HisUpper : is_upper (Znth i (app l (0 :: nil)) 0) = true).
        {
          unfold is_upper.
          apply andb_true_iff.
          split; apply Z.leb_le; lia.
        }
        rewrite HisUpper;
        lia
    end.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - assert (Happ : forall l1 l2,
        sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2).
    {
      intros l1 l2.
      induction l1 as [|a l1 IH]; simpl.
      - lia.
      - rewrite IH.
        destruct (is_upper a); lia.
    }
    match goal with
    | Hlt65 : Znth i (app l (0 :: nil)) 0 < 65,
      Hlen : Zlength l = len,
      Hlt : i < len,
      Hsum : sum = sum_upper_upto i l |- _ =>
        assert (HiNat : (Z.to_nat i < length l)%nat).
        { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite Hlen. lia. }
        assert (Hnth :
          nth (Z.to_nat i) l 0 = Znth i (app l (0 :: nil)) 0).
        { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
        repeat split; auto; try lia;
        rewrite Hsum;
        unfold sum_upper_upto;
        rewrite Z2Nat.inj_add by lia;
        rewrite firstn_S by exact HiNat;
        rewrite Happ;
        simpl;
        rewrite Hnth;
        assert (HisUpper : is_upper (Znth i (app l (0 :: nil)) 0) = false).
        {
          unfold is_upper.
          rewrite Z.leb_gt by lia.
          reflexivity.
        }
        rewrite HisUpper;
        lia
    end.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - assert (Happ : forall l1 l2,
        sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2).
    {
      intros l1 l2.
      induction l1 as [|a l1 IH]; simpl.
      - lia.
      - rewrite IH.
        destruct (is_upper a); lia.
    }
    match goal with
    | Hgt90 : Znth i (app l (0 :: nil)) 0 > 90,
      Hge65 : Znth i (app l (0 :: nil)) 0 >= 65,
      Hlen : Zlength l = len,
      Hlt : i < len,
      Hsum : sum = sum_upper_upto i l |- _ =>
        assert (HiNat : (Z.to_nat i < length l)%nat).
        { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite Hlen. lia. }
        assert (Hnth :
          nth (Z.to_nat i) l 0 = Znth i (app l (0 :: nil)) 0).
        { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
        repeat split; auto; try lia;
        rewrite Hsum;
        unfold sum_upper_upto;
        rewrite Z2Nat.inj_add by lia;
        rewrite firstn_S by exact HiNat;
        rewrite Happ;
        simpl;
        rewrite Hnth;
        assert (HisUpper : is_upper (Znth i (app l (0 :: nil)) 0) = false).
        {
          unfold is_upper.
          rewrite Z.leb_le by lia.
          rewrite Z.leb_gt by lia.
          reflexivity.
        }
        rewrite HisUpper;
        lia
    end.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split.
    + intros k Hk.
      match goal with
      | Hforall : forall k_2 : Z,
          0 <= k_2 /\ k_2 < len -> Znth k_2 l 0 <> 0 |- _ =>
          apply Hforall; lia
      end.
    + match goal with
      | Hige : i >= len,
        Hile : i <= len,
        Hsum : sum = sum_upper_upto i l,
        Hlen : Zlength l = len |- _ =>
          assert (Hi : i = len) by lia;
          subst i;
          unfold problem_66_spec;
          rewrite Hsum;
          unfold sum_upper_upto;
          assert (HlenNat : length l = Z.to_nat len).
          {
            rewrite <- Zlength_correct.
            rewrite Hlen.
            rewrite Z2Nat.id by lia.
            reflexivity.
          }
          rewrite firstn_all2.
          * reflexivity.
          * rewrite HlenNat. lia
      end
Qed.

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
From SimpleC.EE.CAV.verify_20260710_04265831222_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&("n") # Int |-> len).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H0 in H11.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      pose proof H4 as HlenZ.
      rewrite Zlength_correct in HlenZ.
      rewrite <- HlenZ.
      apply Nat2Z.id.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    unfold subseq_state_prefix in H11 |- *.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    rewrite <- H11.
    assert (HiZ : 0 <= i < Zlength l) by (rewrite H4; lia).
    rewrite app_Znth1 in H by exact HiZ.
    rewrite H.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    rewrite H0 in H11 |- *.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      pose proof H4 as HlenZ.
      rewrite Zlength_correct in HlenZ.
      rewrite <- HlenZ.
      apply Nat2Z.id.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    unfold subseq_state_prefix in H11 |- *.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    rewrite <- H11.
    assert (HiZ : 0 <= i < Zlength l) by (rewrite H4; lia).
    rewrite app_Znth1 in H by exact HiZ.
    unfold subseq_step.
    rewrite Z.eqb_refl.
    destruct (Z.eqb_spec (Znth i l 0) 91); [contradiction|reflexivity].
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : state = 1 |- _ =>
        rewrite Hstate in *
    end.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    assert (HiZ : 0 <= i < Zlength l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite Hlen;
          lia
      end.
    }
    match goal with
    | Hch : Znth i (app l (0 :: nil)) 0 = 91 |- _ =>
        rewrite app_Znth1 in Hch by exact HiZ;
        rewrite Hch
    end.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : state = 1 |- _ =>
        rewrite Hstate in *
    end.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    assert (HiZ : 0 <= i < Zlength l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite Hlen;
          lia
      end.
    }
    match goal with
    | Hch : Znth i (app l (0 :: nil)) 0 <> 91 |- _ =>
        rewrite app_Znth1 in Hch by exact HiZ
    end.
    unfold subseq_step.
    change (1 = if Z.eqb (Znth i l 0) 91 then 2 else 1).
    match goal with
    | Hch : Znth i l 0 <> 91 |- _ =>
        destruct (Z.eqb_spec (Znth i l 0) 91); [contradiction|reflexivity]
    end.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : state = 2 |- _ =>
        rewrite Hstate in *
    end.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    assert (HiZ : 0 <= i < Zlength l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite Hlen;
          lia
      end.
    }
    match goal with
    | Hch : Znth i (app l (0 :: nil)) 0 = 93 |- _ =>
        rewrite app_Znth1 in Hch by exact HiZ;
        rewrite Hch
    end.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : state = 2 |- _ =>
        rewrite Hstate in *
    end.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    assert (HiZ : 0 <= i < Zlength l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite Hlen;
          lia
      end.
    }
    match goal with
    | Hch : Znth i (app l (0 :: nil)) 0 <> 93 |- _ =>
        rewrite app_Znth1 in Hch by exact HiZ
    end.
    unfold subseq_step.
    change (2 = if Z.eqb (Znth i l 0) 93 then 3 else 2).
    match goal with
    | Hch : Znth i l 0 <> 93 |- _ =>
        destruct (Z.eqb_spec (Znth i l 0) 93); [contradiction|reflexivity]
    end.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : state = 3 |- _ =>
        rewrite Hstate in *
    end.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    assert (HiZ : 0 <= i < Zlength l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite Hlen;
          lia
      end.
    }
    match goal with
    | Hch : Znth i (app l (0 :: nil)) 0 = 93 |- _ =>
        rewrite app_Znth1 in Hch by exact HiZ;
        rewrite Hch
    end.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : state = 3 |- _ =>
        rewrite Hstate in *
    end.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    assert (HiZ : 0 <= i < Zlength l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite Hlen;
          lia
      end.
    }
    match goal with
    | Hch : Znth i (app l (0 :: nil)) 0 <> 93 |- _ =>
        rewrite app_Znth1 in Hch by exact HiZ
    end.
    unfold subseq_step.
    change (3 = if Z.eqb (Znth i l 0) 93 then 4 else 3).
    match goal with
    | Hch : Znth i l 0 <> 93 |- _ =>
        destruct (Z.eqb_spec (Znth i l 0) 93); [contradiction|reflexivity]
    end.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    assert (Hstate4 : state = 4) by lia.
    rewrite Hstate4 in *.
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      match goal with
      | Hlen : Zlength l = len |- _ =>
          pose proof Hlen as HlenZ;
          rewrite Zlength_correct in HlenZ;
          rewrite <- HlenZ;
          apply Nat2Z.id
      end.
    }
    assert (Hdecomp :
      firstn (Z.to_nat (i + 1)) l =
      firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
    {
      assert (Hi_nat : (Z.to_nat i < length l)%nat).
      {
        rewrite <- Hlen_nat.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      remember (skipn (Z.to_nat i) l) as suf eqn:Hsuf.
      destruct suf as [|x xs].
      - symmetry in Hsuf.
        apply skipn_all_iff in Hsuf.
        lia.
      - assert (Hx : x = Znth i l 0).
        {
          pose proof (nth_skipn (Z.to_nat i) l 0 0) as Hnth.
          symmetry in Hsuf.
          rewrite Hsuf in Hnth.
          simpl in Hnth.
          replace (Z.to_nat i + 0)%nat with (Z.to_nat i) in Hnth by lia.
          unfold Znth.
          exact Hnth.
        }
        rewrite <- (firstn_skipn (Z.to_nat i) l) at 1.
        rewrite <- Hsuf.
        replace (Z.to_nat i + 1)%nat with
            (length (firstn (Z.to_nat i) l) + 1)%nat.
        2: {
          rewrite firstn_length_le by lia.
          lia.
        }
        rewrite firstn_app_2.
        simpl.
        rewrite Hx.
        reflexivity.
    }
    assert (Happ : forall st xs ys,
      subseq_state_list st (xs ++ ys) =
      subseq_state_list (subseq_state_list st xs) ys).
    {
      intros st xs ys.
      revert st ys.
      induction xs as [|x xs IH]; intros st ys; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    match goal with
    | Hprefix : _ = subseq_state_prefix i l |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    | Hprefix : subseq_state_prefix i l = _ |- _ =>
        unfold subseq_state_prefix in Hprefix |- *
    end.
    rewrite Hdecomp.
    rewrite Happ.
    simpl.
    match goal with
    | Hprefix : _ = subseq_state_list 0 (firstn (Z.to_nat i) l) |- _ =>
        rewrite <- Hprefix
    | Hprefix : subseq_state_list 0 (firstn (Z.to_nat i) l) = _ |- _ =>
        rewrite Hprefix
    end.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    assert (Hi : i = len) by lia.
    subst i.
    assert (Hprefix_full :
      subseq_state_prefix len l = subseq_state_list 0 l).
    {
      unfold subseq_state_prefix.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite firstn_all2 by (rewrite Zlength_correct in Hlen; lia);
          reflexivity
      end.
    }
    match goal with
    | Hprefix : state = subseq_state_prefix len l |- _ =>
        rewrite Hprefix_full in Hprefix
    | Hprefix : subseq_state_prefix len l = state |- _ =>
        rewrite Hprefix_full in Hprefix
    end.
    unfold problem_132_spec, bool_of.
    simpl.
    split.
    + discriminate.
    + intro Hstate.
      exfalso.
      match goal with
      | Hneq : state <> 4, Hprefix : state = subseq_state_list 0 l |- _ =>
          apply Hneq;
          rewrite Hprefix;
          exact Hstate
      | Hneq : state <> 4, Hprefix : subseq_state_list 0 l = state |- _ =>
          apply Hneq;
          rewrite <- Hprefix;
          exact Hstate
      end.
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    assert (Hi : i = len) by lia.
    subst i.
    assert (Hprefix_full :
      subseq_state_prefix len l = subseq_state_list 0 l).
    {
      unfold subseq_state_prefix.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          rewrite firstn_all2 by (rewrite Zlength_correct in Hlen; lia);
          reflexivity
      end.
    }
    match goal with
    | Hprefix : state = subseq_state_prefix len l |- _ =>
        rewrite Hprefix_full in Hprefix
    | Hprefix : subseq_state_prefix len l = state |- _ =>
        rewrite Hprefix_full in Hprefix
    end.
    unfold problem_132_spec, bool_of.
    simpl.
    split.
    + intros _.
      match goal with
      | Hstate : state = 4, Hprefix : state = subseq_state_list 0 l |- _ =>
          rewrite <- Hprefix;
          exact Hstate
      | Hstate : state = 4, Hprefix : subseq_state_list 0 l = state |- _ =>
          rewrite Hprefix;
          exact Hstate
      end.
    + intros _.
      reflexivity.
Qed.

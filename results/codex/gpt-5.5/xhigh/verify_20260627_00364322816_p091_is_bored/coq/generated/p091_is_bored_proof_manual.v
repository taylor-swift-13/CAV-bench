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
From SimpleC.EE.CAV.verify_20260627_00364322816_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p091_is_bored.
Local Open Scope sac.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (&( "n") # Int |-> len).
    cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2 : p091_is_bored_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + rewrite app_Znth1 by (rewrite H4; lia).
      reflexivity.
    + rewrite app_Znth1 by (rewrite H4; lia).
      pose proof (H5 i ltac:(rewrite H4; lia)).
      lia.
    + rewrite app_Znth1 by (rewrite H4; lia).
      pose proof (H5 i ltac:(rewrite H4; lia)).
      lia.
    + rewrite app_Znth1 by (rewrite H4; lia).
      apply H7; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_1 : p091_is_bored_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H22, H23, H24 |- *.
      subst chr.
      rewrite <- H22.
      rewrite <- H25.
      unfold bored_add, z_is_space, zbool.
      simpl.
      lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H22, H23, H24 |- *.
      subst chr.
      rewrite <- H25.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H22, H23, H24 |- *.
      subst chr.
      rewrite <- H25.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_2 : p091_is_bored_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H20, H21, H22 |- *.
      subst chr.
      rewrite <- H20.
      rewrite <- H23.
      unfold bored_add, z_is_space, zbool.
      simpl.
      lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H20, H21, H22 |- *.
      subst chr.
      rewrite <- H23.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H20, H21, H22 |- *.
      subst chr.
      rewrite <- H23.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_3 : p091_is_bored_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H21, H22, H23 |- *.
      subst chr.
      rewrite <- H21.
      rewrite <- H24.
      unfold bored_add, z_is_space, zbool.
      simpl.
      lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H21, H22, H23 |- *.
      subst chr.
      rewrite <- H24.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H21, H22, H23 |- *.
      subst chr.
      rewrite <- H24.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_4 : p091_is_bored_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      unfold bored_isi_prefix in H25.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H23.
      rewrite <- H26.
      rewrite <- H25.
      unfold bored_add, z_is_space, zbool.
      simpl.
      destruct (Z.eqb isi 1) eqn:Hisi_eq.
      * apply Z.eqb_eq in Hisi_eq. lia.
      * simpl. lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      rewrite <- H24.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_5 : p091_is_bored_entail_wit_3_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      unfold bored_isi_prefix in H25.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H23.
      rewrite <- H26.
      rewrite <- H25.
      rewrite H4.
      unfold bored_add, z_is_space, zbool.
      simpl.
      lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      rewrite <- H24.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_6 : p091_is_bored_entail_wit_3_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H22, H23, H24 |- *.
      rewrite <- H22.
      rewrite <- H25.
      unfold bored_add, z_is_space, zbool.
      destruct (Z.eqb chr 32) eqn:Hspace.
      * apply Z.eqb_eq in Hspace. lia.
      * simpl. lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H22, H23, H24 |- *.
      rewrite <- H25.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      destruct (Z.eqb chr 46) eqn:Hdot.
      * apply Z.eqb_eq in Hdot. lia.
      * destruct (Z.eqb chr 63) eqn:Hquestion.
        -- apply Z.eqb_eq in Hquestion. lia.
        -- destruct (Z.eqb chr 33) eqn:Hexcl.
           ++ apply Z.eqb_eq in Hexcl. lia.
           ++ destruct (Z.eqb chr 32) eqn:Hspace.
              ** apply Z.eqb_eq in Hspace. lia.
              ** simpl. reflexivity.
    + unfold bored_isi_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H22, H23, H24 |- *.
      rewrite <- H25.
      unfold bored_next_isi, z_is_i, zbool.
      destruct (Z.eqb chr 73) eqn:Hi.
      * apply Z.eqb_eq in Hi. lia.
      * simpl. reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_7 : p091_is_bored_entail_wit_3_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H23.
      rewrite <- H26.
      unfold bored_add, z_is_space, zbool.
      simpl.
      lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      unfold bored_isstart_prefix in H24.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      rewrite <- H24.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      destruct (Z.eqb isstart 1) eqn:Hstart.
      * apply Z.eqb_eq in Hstart. lia.
      * simpl. reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_3_8 : p091_is_bored_entail_wit_3_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + unfold bored_sum_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H23.
      rewrite <- H26.
      unfold bored_add, z_is_space, zbool.
      simpl.
      lia.
    + unfold bored_isstart_prefix in *.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      simpl.
      reflexivity.
    + unfold bored_isi_prefix in *.
      unfold bored_isstart_prefix in H24.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:Hst.
      simpl in H23, H24, H25 |- *.
      subst chr.
      rewrite <- H26.
      rewrite <- H24.
      rewrite H3.
      unfold bored_next_isi, z_is_i, zbool.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_5 : p091_is_bored_entail_wit_5.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    assert (Hlist_app :
      forall (xs ys : list Z) (st : Z * Z * Z),
        bored_state_list (xs ++ ys) st =
        bored_state_list ys (bored_state_list xs st)).
    {
      induction xs as [| a xs IH]; intros ys st; simpl.
      - reflexivity.
      - apply IH.
    }
    assert (Hfirstn_snoc :
      forall (n : nat) (xs : list Z),
        (n < length xs)%nat ->
        firstn (S n) xs = app (firstn n xs) (nth n xs 0 :: nil)).
    {
      induction n as [| n IH]; intros xs Hlt;
        destruct xs as [| a xs]; simpl in *; try lia.
      - reflexivity.
      - rewrite IH by lia.
        reflexivity.
    }
    assert (Hprefix :
      forall (n : nat) (xs : list Z),
        (n <= length xs)%nat ->
        bored_state_after_nat n xs =
        bored_state_list (firstn n xs) (0, 1, 0)).
    {
      induction n as [| n IH]; intros xs Hle.
      - reflexivity.
      - assert (Hlt : (n < length xs)%nat) by lia.
        cbn [bored_state_after_nat].
        rewrite IH by lia.
        rewrite Hfirstn_snoc by exact Hlt.
        rewrite Hlist_app.
        simpl.
        unfold Znth.
        rewrite Nat2Z.id.
        reflexivity.
    }
    assert (Hlen_nat : Z.to_nat len = length l).
    {
      rewrite <- H4.
      rewrite Zlength_correct.
      rewrite Nat2Z.id.
      reflexivity.
    }
    unfold problem_91_spec.
    unfold bored_sum_prefix in H16.
    rewrite Hprefix in H16 by (rewrite Hlen_nat; lia).
    rewrite Hlen_nat in H16.
    rewrite firstn_all in H16.
    destruct (bored_state_list l (0, 1, 0)) as [[total start] in_i].
    simpl in H16 |- *.
    exact H16.
Qed.

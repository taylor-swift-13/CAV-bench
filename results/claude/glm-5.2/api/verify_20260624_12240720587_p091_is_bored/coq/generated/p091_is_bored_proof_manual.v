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
From SimpleC.EE.CAV.verify_20260624_12240720587_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p091_is_bored.
Local Open Scope sac.

Ltac assert_step_helpers :=
  match goal with
  | Hi : 0 <= ?i, Hilt : ?i < ?len, Hzl : Zlength ?l = ?len |- _ =>
    assert (Hznth : Znth i l 0 = Znth i (app l (cons 0 nil)) 0)
      by (symmetry; apply (app_Znth1 0 l (cons 0 nil) i); rewrite Hzl; split; assumption);
    assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l =
      bored_step_z_state (bored_state_after_nat (Z.to_nat i) l) (Znth i l 0))
      by (assert (Hzn : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia);
         rewrite Hzn; assert (Hzinj : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia);
         simpl; rewrite Hzinj; reflexivity)
  end.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process. subst retval.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
    cancel (&( "n") # Int |-> len).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try solve [unfold bored_sum_prefix, bored_state_after_nat; reflexivity];
    try solve [unfold bored_isstart_prefix, bored_state_after_nat; reflexivity];
    try solve [unfold bored_isi_prefix, bored_state_after_nat; reflexivity].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_1 : p091_is_bored_entail_wit_2_1.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    assert (Hadd : bored_add (Znth i l 0) isi0 = 0).
    { unfold bored_add, zbool, z_is_space.
      match goal with H : Znth i l 0 = ?x |- _ => rewrite H end.
      match goal with H : Znth i (app l (cons 0 nil)) 0 = 33 |- _ => rewrite H end.
      destruct (Z.eqb 33 32) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity]. }
    rewrite Hadd. lia.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 33 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. cbn. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 33 |- _ => rewrite H end.
    unfold z_is_i. simpl. destruct (Z.eqb 33 73) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_2 : p091_is_bored_entail_wit_2_2.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    assert (Hadd : bored_add (Znth i l 0) isi0 = 0).
    { unfold bored_add, zbool, z_is_space.
      match goal with H : Znth i l 0 = ?x |- _ => rewrite H end.
      match goal with H : Znth i (app l (cons 0 nil)) 0 = 46 |- _ => rewrite H end.
      destruct (Z.eqb 46 32) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity]. }
    rewrite Hadd. lia.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 46 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. cbn. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 46 |- _ => rewrite H end.
    unfold z_is_i. simpl. destruct (Z.eqb 46 73) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_3 : p091_is_bored_entail_wit_2_3.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    assert (Hadd : bored_add (Znth i l 0) isi0 = 0).
    { unfold bored_add, zbool, z_is_space.
      match goal with H : Znth i l 0 = ?x |- _ => rewrite H end.
      match goal with H : Znth i (app l (cons 0 nil)) 0 = 63 |- _ => rewrite H end.
      destruct (Z.eqb 63 32) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity]. }
    rewrite Hadd. lia.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 63 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. cbn. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 63 |- _ => rewrite H end.
    unfold z_is_i. simpl. destruct (Z.eqb 63 73) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_4 : p091_is_bored_entail_wit_2_4.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 32 |- _ => rewrite H end.
    unfold bored_add, z_is_space, zbool. simpl.
    match goal with H : isi <> 1 |- _ =>
      destruct (Z.eqb isi 1) eqn:E; [apply Z.eqb_eq in E; contradiction | cbn; lia] end.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 32 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. simpl.
    destruct (Z.eqb 32 46); [lia|]. destruct (Z.eqb 32 63); [lia|].
    destruct (Z.eqb 32 33); [lia|]. simpl. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 32 |- _ => rewrite H end.
    unfold z_is_i. simpl. destruct (Z.eqb 32 73) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_5 : p091_is_bored_entail_wit_2_5.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l, Hisi1 : isi = 1 |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 32 |- _ => rewrite H end.
    rewrite Hisi1. unfold bored_add, z_is_space, zbool. cbn. lia.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 32 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. simpl.
    destruct (Z.eqb 32 46); [lia|]. destruct (Z.eqb 32 63); [lia|].
    destruct (Z.eqb 32 33); [lia|]. simpl. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 32 |- _ => rewrite H end.
    unfold z_is_i. simpl. destruct (Z.eqb 32 73) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_6 : p091_is_bored_entail_wit_2_6.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_add, z_is_space, zbool. simpl.
    match goal with H : Znth i (app l (cons 0 nil)) 0 <> 32 |- _ =>
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 32) eqn:E;
      [apply Z.eqb_eq in E; contradiction | cbn; lia] end.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space.
    match goal with
    | Hne33 : Znth i (app l (cons 0 nil)) 0 <> 33,
      Hne63 : Znth i (app l (cons 0 nil)) 0 <> 63,
      Hne46 : Znth i (app l (cons 0 nil)) 0 <> 46,
      Hne32 : Znth i (app l (cons 0 nil)) 0 <> 32 |- _ =>
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 46) eqn:E1;
        [apply Z.eqb_eq in E1; contradiction | ];
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 63) eqn:E2;
        [apply Z.eqb_eq in E2; contradiction | ];
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 33) eqn:E3;
        [apply Z.eqb_eq in E3; contradiction | ];
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 32) eqn:E4;
        [apply Z.eqb_eq in E4; contradiction | ];
      simpl; reflexivity
    end.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    unfold z_is_i. simpl.
    match goal with H : Znth i (app l (cons 0 nil)) 0 <> 73 |- _ =>
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 73) eqn:E;
      [apply Z.eqb_eq in E; contradiction | reflexivity] end.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_7 : p091_is_bored_entail_wit_2_7.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_add, z_is_space, zbool. simpl.
    match goal with H : Znth i (app l (cons 0 nil)) 0 <> 32 |- _ =>
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 32) eqn:E;
      [apply Z.eqb_eq in E; contradiction | cbn; lia] end.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 73 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. simpl.
    destruct (Z.eqb 73 46); [lia|]. destruct (Z.eqb 73 63); [lia|].
    destruct (Z.eqb 73 33); [lia|]. destruct (Z.eqb 73 32); [lia|].
    simpl. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with Heq : Znth i (app l (cons 0 nil)) 0 = 73, Hne : isstart <> 1 |- _ =>
      rewrite Heq; unfold z_is_i; simpl; destruct (Z.eqb isstart 1) eqn:E;
      [apply Z.eqb_eq in E; contradiction | reflexivity] end.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_8 : p091_is_bored_entail_wit_2_8.
Proof.
  pre_process. assert_step_helpers.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold bored_sum_prefix.
    match goal with H : sum = bored_sum_prefix i l |- _ => unfold bored_sum_prefix in H end.
    match goal with H : isi = bored_isi_prefix i l |- _ => unfold bored_isi_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_add, z_is_space, zbool. simpl.
    match goal with H : Znth i (app l (cons 0 nil)) 0 <> 32 |- _ =>
      destruct (Z.eqb (Znth i (app l (cons 0 nil)) 0) 32) eqn:E;
      [apply Z.eqb_eq in E; contradiction | cbn; lia] end.
    unfold bored_isstart_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    match goal with H : Znth i (app l (cons 0 nil)) 0 = 73 |- _ => rewrite H end.
    unfold bored_next_isstart, z_is_delim, z_is_space. simpl.
    destruct (Z.eqb 73 46); [lia|]. destruct (Z.eqb 73 63); [lia|].
    destruct (Z.eqb 73 33); [lia|]. destruct (Z.eqb 73 32); [lia|].
    simpl. reflexivity.
    unfold bored_isi_prefix.
    match goal with H : isstart = bored_isstart_prefix i l |- _ => unfold bored_isstart_prefix in H end.
    match goal with H : bored_state_after_nat _ _ = bored_step_z_state _ _ |- _ => rewrite H end.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [s0 is0 isi0] eqn:Hst.
    cbv beta iota in *. unfold bored_step_z_state. cbv beta iota.
    match goal with H : Znth i l 0 = _ |- _ => rewrite H end.
    unfold bored_next_isi, zbool, z_is_i.
    match goal with Heq : Znth i (app l (cons 0 nil)) 0 = 73, His1 : isstart = 1 |- _ =>
      rewrite Heq, His1; unfold z_is_i; simpl; reflexivity end.
Qed.

Lemma proof_of_p091_is_bored_return_wit_1 : p091_is_bored_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_91_spec.
    assert (Hi_len : i = len) by lia.
    assert (Hzl : Zlength l = len) by assumption.
    assert (Hsum : sum = bored_sum_prefix (Zlength l) l).
    { match goal with H : sum = bored_sum_prefix i l |- _ => rewrite <- Hzl, <- Hi_len; exact H end. }
    rewrite Hsum. unfold bored_sum_prefix.
    assert (Hlen : Z.to_nat (Zlength l) = length l).
    { rewrite <- Nat2Z.id.
      assert (Hzl2 : Z.of_nat (length l) = Zlength l) by (rewrite Hzl; rewrite Nat2Z.id; reflexivity).
      rewrite Hzl2. apply Nat2Z.id. }
    rewrite Hlen.
    assert (Hfold : forall (l1 l2 : list Z) (st : Z * Z * Z),
      bored_state_list (l1 ++ l2) st = bored_state_list l2 (bored_state_list l1 st))
      by (induction l1; intros l2 st; simpl; [reflexivity | apply IHl1]).
    assert (Hfirstn_app : forall (n : nat) (l0 : list Z),
      (n < length l0)%nat ->
      firstn (S n) l0 = firstn n l0 ++ cons (nth n l0 0) nil)
      by (induction n; intros l0 Hlt; [destruct l0; inversion Hlt; simpl; reflexivity |
        destruct l0 as [| a rest]; inversion Hlt; simpl; f_equal; apply (IHn rest); simpl in Hlt; lia]).
    assert (HZnth_nat : forall (n : nat) (l0 : list Z), Znth (Z.of_nat n) l0 0 = nth n l0 0)
      by (intros n l0; unfold Znth; rewrite Nat2Z.id; reflexivity).
    assert (Hstep_eq : forall (n : nat) (l0 : list Z),
      bored_step_z_state (bored_state_after_nat n l0) (Znth (Z.of_nat n) l0 0) = bored_state_after_nat (S n) l0)
      by (intros; simpl; reflexivity).
    assert (Hbsl_cons : forall (x : Z) (st : Z * Z * Z),
      bored_state_list (cons x nil) st = bored_step_z_state st x)
      by (intros; simpl; reflexivity).
    assert (Hconn : forall (n : nat) (l0 : list Z),
      (n <= length l0)%nat ->
      bored_state_list (firstn n l0) (0, 1, 0) = bored_state_after_nat n l0).
    { induction n; intros l0 Hle.
      - reflexivity.
      - destruct l0 as [| a rest] eqn:Hl.
        + inversion Hle.
        + assert (Hlt : (n < length (a :: rest))%nat) by lia.
          pose proof (Hfirstn_app n (a :: rest) Hlt) as Hfa.
          rewrite Hfa, Hfold, Hbsl_cons, (IHn (a :: rest)). 2: lia.
          rewrite <- HZnth_nat. apply Hstep_eq. }
    rewrite <- (Hconn (length l) l (le_n)).
    rewrite firstn_all. reflexivity.
Qed.

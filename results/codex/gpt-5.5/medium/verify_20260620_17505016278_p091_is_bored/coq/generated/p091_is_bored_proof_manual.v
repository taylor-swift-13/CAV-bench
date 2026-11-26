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
From SimpleC.EE.CAV.verify_20260620_17505016278_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p091_is_bored.
Local Open Scope sac.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  repeat (split_pure_spatial || split_pures).
  all: try solve [
    cancel (&("n") # Int |-> len);
    cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil)) ].
  all: dump_pre_spatial; simpl; auto; try lia; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_1 : p091_is_bored_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 33).
  { rewrite <- H. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, 1, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    simpl.
    replace (sum0 + 0) with sum0 by lia.
    reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_2 : p091_is_bored_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 46).
  { rewrite <- H. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, 1, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    simpl.
    replace (sum0 + 0) with sum0 by lia.
    reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_3 : p091_is_bored_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 63).
  { rewrite <- H. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, 1, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    simpl.
    replace (sum0 + 0) with sum0 by lia.
    reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_4 : p091_is_bored_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 32).
  { rewrite <- H2. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, isstart, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    simpl.
    destruct (Z.eqb isi0 1) eqn:Hisi.
    - apply Z.eqb_eq in Hisi. contradiction.
    - replace (sum0 + 0) with sum0 by lia.
      reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_5 : p091_is_bored_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 32).
  { rewrite <- H2. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum + 1, isstart, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    subst isi0.
    simpl.
    reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_6 : p091_is_bored_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hneq33 : Znth i l 0 <> 33).
  { intro HC; apply H. rewrite app_Znth1 by lia. exact HC. }
  assert (Hneq63 : Znth i l 0 <> 63).
  { intro HC; apply H0. rewrite app_Znth1 by lia. exact HC. }
  assert (Hneq46 : Znth i l 0 <> 46).
  { intro HC; apply H1. rewrite app_Znth1 by lia. exact HC. }
  assert (Hneq32 : Znth i l 0 <> 32).
  { intro HC; apply H2. rewrite app_Znth1 by lia. exact HC. }
  assert (Hneq73 : Znth i l 0 <> 73).
  { intro HC; apply H3. rewrite app_Znth1 by lia. exact HC. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, 0, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    destruct (Z.eqb (Znth i l 0) 46) eqn:E46; [apply Z.eqb_eq in E46; contradiction|].
    destruct (Z.eqb (Znth i l 0) 63) eqn:E63; [apply Z.eqb_eq in E63; contradiction|].
    destruct (Z.eqb (Znth i l 0) 33) eqn:E33; [apply Z.eqb_eq in E33; contradiction|].
    destruct (Z.eqb (Znth i l 0) 32) eqn:E32; [apply Z.eqb_eq in E32; contradiction|].
    destruct (Z.eqb (Znth i l 0) 73) eqn:E73; [apply Z.eqb_eq in E73; contradiction|].
    simpl.
    replace (sum0 + 0) with sum0 by lia.
    reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_7 : p091_is_bored_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 73).
  { rewrite <- H4. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, 0, 0)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    simpl.
    destruct (Z.eqb isstart0 1) eqn:Hisstart.
    - apply Z.eqb_eq in Hisstart. contradiction.
    - replace (sum0 + 0) with sum0 by lia.
      reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_entail_wit_2_8 : p091_is_bored_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hc : Znth i l 0 = 73).
  { rewrite <- H4. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hstep : bored_state_after_nat (Z.to_nat (i + 1)) l = (sum, 0, 1)).
  {
    unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix in *.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum0 isstart0] isi0] eqn:?.
    simpl in *.
    subst sum isstart isi.
    unfold bored_add, bored_next_isstart, bored_next_isi, z_is_space, z_is_i, z_is_delim, zbool in *.
    rewrite Hc.
    subst isstart0.
    simpl.
    replace (sum0 + 0) with sum0 by lia.
    reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto; try lia.
  all: unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; rewrite Hstep; simpl; reflexivity.
Qed. 

Lemma proof_of_p091_is_bored_return_wit_1 : p091_is_bored_return_wit_1.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  subst i.
  assert (Happ_state : forall xs ys st,
    bored_state_list (xs ++ ys) st = bored_state_list ys (bored_state_list xs st)).
  {
    induction xs as [|x xs IH]; intros ys st; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  assert (Hprefix : forall pre rest,
    bored_state_after_nat (length pre) (pre ++ rest) = bored_state_list pre (0, 1, 0)).
  {
    intro pre.
    pattern pre.
    apply rev_ind.
    - intro rest. simpl. reflexivity.
    - intros x xs IH rest.
      rewrite length_app.
      simpl length.
      replace (length xs + 1)%nat with (S (length xs)) by lia.
      simpl bored_state_after_nat.
      rewrite <- app_assoc.
      rewrite IH.
      rewrite Happ_state.
      destruct (bored_state_list xs (0, 1, 0)) as [[sum0 isstart0] isi0] eqn:?.
      simpl.
      replace (Znth (Z.of_nat (length xs)) (xs ++ x :: rest) 0) with x.
      2: {
        rewrite app_Znth2 by (rewrite Zlength_correct; lia).
        rewrite Zlength_correct.
        replace (Z.of_nat (length xs) - Z.of_nat (length xs)) with 0 by lia.
        simpl. reflexivity.
      }
      unfold bored_step_z_state.
      reflexivity.
  }
  assert (Hspec : problem_91_spec l sum).
  {
    unfold problem_91_spec.
    rewrite H14.
    unfold bored_sum_prefix.
    replace (Z.to_nat len) with (length l) by (rewrite <- H2, Zlength_correct; lia).
    pose proof (Hprefix l nil) as Hp.
    rewrite app_nil_r in Hp.
    rewrite Hp.
    destruct (bored_state_list l (0, 1, 0)) as [[sum0 isstart0] isi0].
    simpl. reflexivity.
  }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (CharArray.full S_pre (len + 1) (l ++ 0 :: nil))].
  all: dump_pre_spatial; simpl; auto.
Qed. 

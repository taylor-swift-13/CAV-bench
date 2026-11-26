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
From SimpleC.EE.CAV.verify_20260804_01022831263_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p091_is_bored.
Local Open Scope sac.

Lemma bored_sum_prefix_0 : forall l, bored_sum_prefix 0 l = 0.
Proof. intros. unfold bored_sum_prefix. simpl. reflexivity. Qed.

Lemma bored_isstart_prefix_0 : forall l, bored_isstart_prefix 0 l = 1.
Proof. intros. unfold bored_isstart_prefix. simpl. reflexivity. Qed.

Lemma bored_isi_prefix_0 : forall l, bored_isi_prefix 0 l = 0.
Proof. intros. unfold bored_isi_prefix. simpl. reflexivity. Qed.

Lemma Z_to_nat_S_nonneg : forall i, 0 <= i -> Z.to_nat (i+1) = S (Z.to_nat i).
Proof. intros. rewrite Z2Nat.inj_add; lia. Qed.

Lemma Znth_Z_of_nat_Z_to_nat : forall (A : Type) (i : Z) (l : list A) (d : A),
  0 <= i -> Znth (Z.of_nat (Z.to_nat i)) l d = Znth i l d.
Proof. intros. rewrite Z2Nat.id by auto. reflexivity. Qed.

Lemma bored_state_after_nat_S_step : forall i l,
  0 <= i ->
  bored_state_after_nat (Z.to_nat (i+1)) l =
  match bored_state_after_nat (Z.to_nat i) l with
  | ((sum, isstart), isi) =>
      (sum + bored_add (Znth i l 0) isi,
       bored_next_isstart (Znth i l 0) isstart,
       bored_next_isi (Znth i l 0) isstart)
  end.
Proof.
  intros. rewrite Z_to_nat_S_nonneg by auto. simpl.
  rewrite Znth_Z_of_nat_Z_to_nat by auto.
  destruct (bored_state_after_nat (Z.to_nat i) l) as [[sum isstart] isi].
  reflexivity.
Qed.

Lemma bored_sum_prefix_step : forall i l,
  0 <= i ->
  bored_sum_prefix (i+1) l =
  bored_sum_prefix i l + bored_add (Znth i l 0) (bored_isi_prefix i l).
Proof.
  intros. unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix.
  rewrite bored_state_after_nat_S_step by auto.
  destruct (bored_state_after_nat (Z.to_nat i) l) as [[s is] ii].
  reflexivity.
Qed.

Lemma bored_isstart_prefix_step : forall i l,
  0 <= i ->
  bored_isstart_prefix (i+1) l =
  bored_next_isstart (Znth i l 0) (bored_isstart_prefix i l).
Proof.
  intros. unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix.
  rewrite bored_state_after_nat_S_step by auto.
  destruct (bored_state_after_nat (Z.to_nat i) l) as [[s is] ii].
  reflexivity.
Qed.

Lemma bored_isi_prefix_step : forall i l,
  0 <= i ->
  bored_isi_prefix (i+1) l =
  bored_next_isi (Znth i l 0) (bored_isstart_prefix i l).
Proof.
  intros. unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix.
  rewrite bored_state_after_nat_S_step by auto.
  destruct (bored_state_after_nat (Z.to_nat i) l) as [[s is] ii].
  reflexivity.
Qed.

Lemma bored_add_upper : forall c isi, bored_add c isi <= 1.
Proof. intros. unfold bored_add, zbool. destruct (z_is_space c), (Z.eqb isi 1); simpl; lia. Qed.

Lemma bored_sum_prefix_le_i : forall i l, 0 <= i -> bored_sum_prefix i l <= i.
Proof.
  intros i l Hi.
  pattern i. apply Zlt_0_ind; auto.
  clear i Hi. intros i IH Hi.
  destruct (Z.eq_dec i 0).
  - subst. rewrite bored_sum_prefix_0. lia.
  - replace i with ((i-1) + 1) by lia.
    rewrite bored_sum_prefix_step with (i := i-1) by lia.
    pose proof (bored_add_upper (Znth (i-1) l 0) (bored_isi_prefix (i-1) l)).
    assert (Hprev : bored_sum_prefix (i-1) l <= i-1) by (apply IH; lia).
    lia.
Qed.

Lemma z_is_delim_33 : z_is_delim 33 = true.
Proof. unfold z_is_delim. rewrite !Z.eqb_refl. reflexivity. Qed.

Lemma z_is_delim_46 : z_is_delim 46 = true.
Proof. unfold z_is_delim. rewrite !Z.eqb_refl. reflexivity. Qed.

Lemma z_is_delim_63 : z_is_delim 63 = true.
Proof. unfold z_is_delim. rewrite !Z.eqb_refl. reflexivity. Qed.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel. rewrite H. cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite bored_sum_prefix_0. reflexivity.
    + dump_pre_spatial. rewrite bored_isstart_prefix_0. reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_0. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_safety_wit_8 : p091_is_bored_safety_wit_8.
Proof. Admitted.

Lemma Znth_app_l_lt : forall i l,
  0 <= i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof. Admitted.

Lemma proof_of_p091_is_bored_entail_wit_2_1 : p091_is_bored_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 33). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H8. rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (33 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart. rewrite z_is_delim_33. reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (33 =? 73)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_2 : p091_is_bored_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 46). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. subst sum.
      rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (46 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart. rewrite z_is_delim_46. reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (46 =? 73)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_3 : p091_is_bored_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 63). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. subst sum. rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (63 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart. rewrite z_is_delim_63. reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (63 =? 73)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_4 : p091_is_bored_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 32). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H2.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. subst sum. rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (32 =? 32)%Z with true by apply Z.eqb_refl. simpl.
      replace (bored_isi_prefix i l =? 1)%Z with false.
      2: { symmetry; apply Z.eqb_neq; rewrite H11; auto. }
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart, z_is_delim, z_is_space.
      replace (32 =? 46)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (32 =? 63)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (32 =? 33)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (32 =? 32)%Z with true by apply Z.eqb_refl. reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (32 =? 73)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_5 : p091_is_bored_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 32). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H8. rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (32 =? 32)%Z with true by apply Z.eqb_refl. simpl.
      rewrite H9. replace (1 =? 1)%Z with true by apply Z.eqb_refl.
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart, z_is_delim, z_is_space.
      replace (32 =? 46)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (32 =? 63)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (32 =? 33)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (32 =? 32)%Z with true by apply Z.eqb_refl. reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (32 =? 73)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_6 : p091_is_bored_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr_id : Znth i (app l (cons 0 nil)) 0 = Znth i l 0). {
    apply Znth_app_l_lt. split; [lia|rewrite HZlen_l; lia].
  }
  (* Character is not 33, 63, 46, 32, 73 *)
  assert (Hchr_not32 : Znth i l 0 <> 32). {
    intro Heq. apply H3. rewrite <- Hchr_id. exact Heq.
  }
  assert (Hchr_not73 : Znth i l 0 <> 73). {
    intro Heq. apply H4. rewrite <- Hchr_id. exact Heq.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H7. rewrite bored_sum_prefix_step by lia.
      unfold bored_add, zbool, z_is_space, z_is_i.
      rewrite Z.eqb_neq by auto.
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      rewrite Z.eqb_neq by (intro; apply H0; rewrite <- Hchr_id; exact H).
      rewrite Z.eqb_neq by (intro; apply H1; rewrite <- Hchr_id; exact H).
      rewrite Z.eqb_neq by (intro; apply H2; rewrite <- Hchr_id; exact H).
      rewrite Z.eqb_neq by auto.
      reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      unfold bored_next_isi, zbool, z_is_i.
      rewrite Z.eqb_neq by auto.
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_7 : p091_is_bored_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 73). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H7. rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (73 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart, z_is_delim, z_is_space.
      replace (73 =? 46)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (73 =? 63)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (73 =? 33)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (73 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (73 =? 73)%Z with true by apply Z.eqb_refl. simpl.
      rewrite H9. replace (bored_isstart_prefix i l =? 1)%Z with false.
      2: { symmetry; apply Z.eqb_neq; auto. }
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_8 : p091_is_bored_entail_wit_2_8.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength S_pre (len+1) (app l (cons 0 nil))).
  Intros_p HZlen.
  assert (HZlen_l : Zlength l = len). {
    rewrite Zlength_app in HZlen. rewrite Zlength_cons, Zlength_nil in HZlen. simpl in HZlen. lia.
  }
  assert (Hchr : Znth i l 0 = 73). {
    rewrite <- (Znth_app_l_lt i l). 2: split; [lia|rewrite HZlen_l; lia].
    exact H.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H7. rewrite bored_sum_prefix_step by lia.
      rewrite Hchr. unfold bored_add, zbool, z_is_space.
      replace (73 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      simpl. lia.
    + dump_pre_spatial. rewrite bored_isstart_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isstart, z_is_delim, z_is_space.
      replace (73 =? 46)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (73 =? 63)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (73 =? 33)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      replace (73 =? 32)%Z with false by (symmetry; apply Z.eqb_neq; discriminate).
      reflexivity.
    + dump_pre_spatial. rewrite bored_isi_prefix_step by lia.
      rewrite Hchr. unfold bored_next_isi, zbool, z_is_i.
      replace (73 =? 73)%Z with true by apply Z.eqb_refl. simpl.
      rewrite H9. replace (1 =? 1)%Z with true by apply Z.eqb_refl.
      simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p091_is_bored_return_wit_1 : p091_is_bored_return_wit_1.
Proof. Admitted.
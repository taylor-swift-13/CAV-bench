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
From SimpleC.EE.CAV.verify_20260704_170402590_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_62 : p067_fruit_distribution_safety_wit_62.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fruit_output_safe, fruit_output in *.
    destruct H6 as [[_ _] [_ Hout_hi]].
    rewrite H10, H11.
    unfold int_max in *.
    lia.
  - dump_pre_spatial.
    unfold fruit_output_safe, fruit_output in *.
    destruct H6 as [[_ _] [Hout_lo _]].
    rewrite H10, H11.
    unfold int_min in *.
    lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_63 : p067_fruit_distribution_safety_wit_63.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fruit_output_safe in *.
    destruct H6 as [[_ Htot_hi] [_ _]].
    unfold int_max in *.
    lia.
  - dump_pre_spatial.
    unfold fruit_output_safe in *.
    destruct H6 as [[Htot_lo _] [_ _]].
    unfold int_min in *.
    lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H.
    cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try lia;
      try (unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix; simpl; reflexivity);
      try (intros [[? ?] ?]; lia).
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2 : p067_fruit_distribution_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite app_Znth1 by (rewrite H3; lia).
      reflexivity.
    + rewrite app_Znth1 by (rewrite H3; lia).
      unfold ascii_range in H5.
      specialize (H5 i).
      assert (0 <= i < Zlength l) by (rewrite H3; lia).
      lia.
    + rewrite app_Znth1 by (rewrite H3; lia).
      unfold ascii_range in H5.
      specialize (H5 i).
      assert (0 <= i < Zlength l) by (rewrite H3; lia).
      lia.
    + rewrite app_Znth1 by (rewrite H3; lia).
      intros [H48 H57].
      apply H20.
      split; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_3_1 : p067_fruit_distribution_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_2 : p067_fruit_distribution_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_3 : p067_fruit_distribution_entail_wit_3_3.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_4 : p067_fruit_distribution_entail_wit_3_4.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_5 : p067_fruit_distribution_entail_wit_3_5.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_6 : p067_fruit_distribution_entail_wit_3_6.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_7 : p067_fruit_distribution_entail_wit_3_7.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_8 : p067_fruit_distribution_entail_wit_3_8.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_9 : p067_fruit_distribution_entail_wit_3_9.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_3_10 : p067_fruit_distribution_entail_wit_3_10.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_4 : p067_fruit_distribution_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros [[Hlt H48] H57].
    unfold fruit_state_safe in H5.
    destruct H5 as [_ H5].
    specialize (H5 (i + 1)).
    assert (0 <= i + 1 < Zlength l) by (rewrite H2; lia).
    specialize (H5 H22).
    unfold fruit_digit_update_safe in H5.
    specialize (H5 ltac:(unfold is_digit; lia)).
    rewrite <- H21 in H5.
    exact H5.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_5 : p067_fruit_distribution_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + assert (i = len) by lia.
      subst i.
      exact H17.
    + assert (i = len) by lia.
      subst i.
      exact H18.
    + assert (i = len) by lia.
      subst i.
      exact H19.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_1 : p067_fruit_distribution_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      replace (Zlength l) with len by (symmetry; exact H5).
      rewrite <- H18, <- H20.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn1b : (num1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      rewrite Hcurb, Hn1b.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      replace (Zlength l) with len by (symmetry; exact H5).
      rewrite <- H18, <- H19, <- H20.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn2b : (num2 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      rewrite Hcurb, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_2 : p067_fruit_distribution_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      replace (Zlength l) with len by (symmetry; exact H5).
      rewrite <- H18, <- H20.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn1b : (num1 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      replace (Zlength l) with len by (symmetry; exact H5).
      rewrite <- H18, <- H19, <- H20.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn2b : (num2 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      rewrite Hcurb, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_3 : p067_fruit_distribution_entail_wit_6_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      assert (Hcurf : (cur <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b, Hcurf.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hn2 : ?n2 = fruit_num2_prefix len l |- _ =>
          replace (fruit_num2_prefix len l) with n2 by exact (eq_sym Hn2)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      assert (Hn2b : (num2 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      rewrite Hcurb, Hn1b, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_4 : p067_fruit_distribution_entail_wit_6_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      assert (Hcurf : (cur <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b, Hcurf.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hn2 : ?n2 = fruit_num2_prefix len l |- _ =>
          replace (fruit_num2_prefix len l) with n2 by exact (eq_sym Hn2)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      assert (Hn2b : (num2 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_5 : p067_fruit_distribution_entail_wit_6_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hn2 : ?n2 = fruit_num2_prefix len l |- _ =>
          replace (fruit_num2_prefix len l) with n2 by exact (eq_sym Hn2)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      assert (Hn2b : (num2 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      assert (Hcurf : (cur <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b, Hn2b, Hcurf.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_6 : p067_fruit_distribution_entail_wit_6_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hn2 : ?n2 = fruit_num2_prefix len l |- _ =>
          replace (fruit_num2_prefix len l) with n2 by exact (eq_sym Hn2)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = true) by (apply Z.leb_le; lia).
      assert (Hn1b : (num1 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      assert (Hn2b : (num2 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_7 : p067_fruit_distribution_entail_wit_6_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn1b : (num1 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn1b.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hn2 : ?n2 = fruit_num2_prefix len l |- _ =>
          replace (fruit_num2_prefix len l) with n2 by exact (eq_sym Hn2)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn2b : (num2 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_6_8 : p067_fruit_distribution_entail_wit_6_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn1b : (num1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
      rewrite Hcurb, Hn1b.
      reflexivity.
    + unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Hlen : Zlength l = len |- _ =>
          replace (Zlength l) with len by (symmetry; exact Hlen)
      end.
      match goal with
      | Hn1 : ?n1 = fruit_num1_prefix len l |- _ =>
          replace (fruit_num1_prefix len l) with n1 by exact (eq_sym Hn1)
      end.
      match goal with
      | Hn2 : ?n2 = fruit_num2_prefix len l |- _ =>
          replace (fruit_num2_prefix len l) with n2 by exact (eq_sym Hn2)
      end.
      match goal with
      | Hcur : ?c = fruit_cur_prefix len l |- _ =>
          replace (fruit_cur_prefix len l) with c by exact (eq_sym Hcur)
      end.
      assert (Hcurb : (0 <=? cur)%Z = false) by (apply Z.leb_gt; lia).
      assert (Hn2b : (num2 <? 0)%Z = false) by (apply Z.ltb_ge; lia).
      rewrite Hcurb, Hn2b.
      reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_return_wit_1 : p067_fruit_distribution_return_wit_1.
Proof. Admitted. 

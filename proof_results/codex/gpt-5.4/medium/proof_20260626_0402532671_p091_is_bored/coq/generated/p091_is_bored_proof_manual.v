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
From SimpleC.EE.CAV.proof_20260626_0402532671_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Lia.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p091_is_bored.
Local Open Scope sac.

Ltac bored_prep :=
  pre_process;
  subst;
  repeat rewrite app_Znth1 in * by lia.

Ltac bored_step_unfold i l :=
  unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix;
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia;
  simpl bored_state_after_nat;
  rewrite Z2Nat.id by lia;
  destruct (bored_state_after_nat (Z.to_nat i) l) as ((sum0, isstart0), isi0) eqn:?Hst;
  simpl in *.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  unfold p091_is_bored_entail_wit_1.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_1 : p091_is_bored_entail_wit_2_1.
Proof.
  unfold p091_is_bored_entail_wit_2_1.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 33 |- _ => rewrite Hc
      end.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 33 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 33 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_2 : p091_is_bored_entail_wit_2_2.
Proof.
  unfold p091_is_bored_entail_wit_2_2.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 46 |- _ => rewrite Hc
      end.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 46 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 46 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_3 : p091_is_bored_entail_wit_2_3.
Proof.
  unfold p091_is_bored_entail_wit_2_3.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 63 |- _ => rewrite Hc
      end.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 63 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 63 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_4 : p091_is_bored_entail_wit_2_4.
Proof.
  unfold p091_is_bored_entail_wit_2_4.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 32 |- _ => rewrite Hc
      end.
      simpl.
      destruct (Z.eqb_spec isi0 1) as [Heq|Hneq].
      * unfold bored_isi_prefix in H4.
        rewrite Hst in H4.
        simpl in H4.
        exfalso; apply H4; exact Heq.
      * lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 32 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 32 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_5 : p091_is_bored_entail_wit_2_5.
Proof.
  unfold p091_is_bored_entail_wit_2_5.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 32 |- _ => rewrite Hc
      end.
      unfold bored_isi_prefix in H15.
      rewrite Hst in H15.
      simpl in H15.
      rewrite <- H15.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 32 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 32 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_6 : p091_is_bored_entail_wit_2_6.
Proof.
  unfold p091_is_bored_entail_wit_2_6.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      destruct (Z.eqb_spec (Znth i l 0) 32); [congruence | simpl; lia].
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      destruct (Z.eqb_spec (Znth i l 0) 46); [congruence |].
      destruct (Z.eqb_spec (Znth i l 0) 63); [congruence |].
      destruct (Z.eqb_spec (Znth i l 0) 33); [congruence |].
      destruct (Z.eqb_spec (Znth i l 0) 32); [congruence |].
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      destruct (Z.eqb_spec (Znth i l 0) 73); [congruence | reflexivity].
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_7 : p091_is_bored_entail_wit_2_7.
Proof.
  unfold p091_is_bored_entail_wit_2_7.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 73 |- _ => rewrite Hc
      end.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 73 |- _ => rewrite Hc
      end.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 73 |- _ => rewrite Hc
      end.
      simpl.
      destruct (Z.eqb_spec isstart0 1) as [Heq|Hneq].
      * match goal with
        | Hbad : bored_isstart_prefix i l <> 1 |- _ =>
            unfold bored_isstart_prefix in Hbad;
            rewrite Hst in Hbad;
            simpl in Hbad;
            exfalso; apply Hbad; exact Heq
        end.
      * reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_8 : p091_is_bored_entail_wit_2_8.
Proof.
  unfold p091_is_bored_entail_wit_2_8.
  intros.
  bored_prep.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; try reflexivity; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_add, zbool, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 73 |- _ => rewrite Hc
      end.
      simpl.
      lia.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isstart, z_is_delim, z_is_space.
      match goal with
      | Hc : Znth i l 0 = 73 |- _ => rewrite Hc
      end.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      bored_step_unfold i l.
      unfold bored_next_isi, zbool, z_is_i.
      match goal with
      | Hc : Znth i l 0 = 73 |- _ => rewrite Hc
      end.
      unfold bored_isstart_prefix in H14.
      rewrite Hst in H14.
      simpl in H14.
      rewrite <- H14.
      simpl.
      reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
Qed.

Lemma proof_of_p091_is_bored_return_wit_1 : p091_is_bored_return_wit_1.
Proof.
  unfold p091_is_bored_return_wit_1.
  intros.
  bored_prep.
  assert (i = Zlength l) by lia.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold problem_91_spec, bored_sum_prefix.
      assert (Hbored_state_list_app : forall l1 l2 st,
        bored_state_list (app l1 l2) st = bored_state_list l2 (bored_state_list l1 st)).
      {
        intros l1; induction l1 as [|a l1 IH]; intros l2 st; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hbored_prefix_full : forall prefix suffix,
        bored_state_after_nat (length prefix) (app prefix suffix) =
        bored_state_list prefix (0, 1, 0)).
      {
        intro prefix.
        pattern prefix.
        apply rev_ind.
        - intro suffix. reflexivity.
        - intros x pref IH suffix.
          rewrite length_app. simpl.
          replace (length pref + 1)%nat with (S (length pref)) by lia.
          simpl bored_state_after_nat.
          replace (bored_state_after_nat (length pref) ((pref ++ x :: nil) ++ suffix))
            with (bored_state_after_nat (length pref) (pref ++ (x :: nil ++ suffix)))
            by (rewrite <- app_assoc; reflexivity).
          replace (Znth (Z.of_nat (length pref)) ((pref ++ x :: nil) ++ suffix) 0)
            with (Znth (Z.of_nat (length pref)) (pref ++ (x :: nil ++ suffix)) 0)
            by (rewrite <- app_assoc; reflexivity).
          rewrite (IH (x :: nil ++ suffix)).
          assert (Hznth : Znth (Z.of_nat (length pref)) (pref ++ (x :: nil ++ suffix)) 0 = x).
          {
            rewrite app_Znth2.
            - rewrite Zlength_correct. simpl.
              replace (Z.of_nat (length pref) - Z.of_nat (length pref)) with 0 by lia.
              reflexivity.
            - rewrite Zlength_correct. lia.
          }
          rewrite Hznth.
          rewrite Hbored_state_list_app.
          simpl.
          destruct (bored_state_list pref (0, 1, 0)) as ((sum0, isstart0), isi0) eqn:Hst.
          reflexivity.
      }
      replace (Z.to_nat (Zlength l)) with (length l) by (rewrite Zlength_correct; lia).
      replace (bored_state_after_nat (length l) l) with (bored_state_after_nat (length l) (app l nil))
        by (fold app; rewrite app_nil_r; reflexivity).
      specialize (Hbored_prefix_full l nil).
      remember (bored_state_list l (0, 1, 0)) as st eqn:Hst.
      destruct st as ((sum1, isstart1), isi1).
      simpl in *.
      apply (f_equal (fun st => let '(sum, _, _) := st in sum)) in Hbored_prefix_full.
      simpl in Hbored_prefix_full.
      exact Hbored_prefix_full.
Qed.

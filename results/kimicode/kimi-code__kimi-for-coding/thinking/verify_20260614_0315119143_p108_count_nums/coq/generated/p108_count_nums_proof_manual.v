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
From SimpleC.EE.CAV.verify_20260614_0315119143_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

(* Helper lemmas about sublist and Znth *)

Lemma sublist_0_0_nil : forall (l : list Z),
  sublist 0 0 l = nil.
Proof.
  intros l. unfold sublist. simpl. reflexivity.
Qed.

Lemma sublist_S_app : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros l i Hi.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  rewrite Hsplit.
  rewrite sublist_single with (d := 0) by lia.
  reflexivity.
Qed.

(* Helper lemmas about count_nums_impl *)

Lemma count_nums_impl_nil : count_nums_impl nil = 0.
Proof.
  unfold count_nums_impl. simpl. reflexivity.
Qed.

Lemma count_nums_impl_app : forall (l : list Z) (a : Z),
  count_nums_impl (l ++ a :: nil) =
  count_nums_impl l + (if Z.gtb (sum_digits a) 0 then 1 else 0).
Proof.
  intros l a.
  unfold count_nums_impl.
  rewrite filter_app, length_app, Nat2Z.inj_add.
  destruct (Z.gtb (sum_digits a) 0) eqn:Hgt.
  - replace (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (a :: nil))) with 1%nat by (simpl; rewrite Hgt; reflexivity).
    lia.
  - replace (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (a :: nil))) with 0%nat by (simpl; rewrite Hgt; reflexivity).
    lia.
Qed.

Lemma count_nums_impl_sublist_S : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  count_nums_impl (sublist 0 (i + 1) l) =
  count_nums_impl (sublist 0 i l) + (if Z.gtb (sum_digits (Znth i l 0)) 0 then 1 else 0).
Proof.
  intros l i Hi.
  rewrite sublist_S_app by lia.
  rewrite count_nums_impl_app.
  reflexivity.
Qed.

Lemma count_nums_impl_sublist_full : forall (l : list Z),
  count_nums_impl (sublist 0 (Zlength l) l) = count_nums_impl l.
Proof.
  intros l. unfold sublist. simpl.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma count_nums_impl_nonneg : forall (l : list Z),
  0 <= count_nums_impl l.
Proof.
  intros l. unfold count_nums_impl. apply Zle_0_nat.
Qed.

Lemma count_nums_impl_le_Zlength : forall (l : list Z),
  count_nums_impl l <= Zlength l.
Proof.
  intros l.
  unfold count_nums_impl.
  rewrite Zlength_correct.
  apply Nat2Z.inj_le.
  apply filter_length_le.
Qed.

Lemma count_nums_prefix_num_bound : forall (i : Z) (l : list Z) (num : Z),
  count_nums_prefix i l num -> num <= i.
Proof.
  intros i l num H.
  unfold count_nums_prefix in H. destruct H as [Hi Hcount].
  rewrite Hcount.
  apply Z.le_trans with (Zlength (sublist 0 i l)).
  - apply count_nums_impl_le_Zlength.
  - rewrite Zlength_sublist by lia. lia.
Qed.

Lemma count_nums_prefix_num_nonneg : forall (i : Z) (l : list Z) (num : Z),
  count_nums_prefix i l num -> 0 <= num.
Proof.
  intros i l num H.
  unfold count_nums_prefix in H. destruct H as [_ Hcount].
  rewrite Hcount. apply count_nums_impl_nonneg.
Qed.

(* Helper lemmas about digit_scan_state and signed_digit_loop *)

Lemma signed_digit_loop_unroll : forall (fuel : nat) (w sum : Z),
  fuel <> 0%nat ->
  w >= 10 ->
  signed_digit_loop fuel w sum = signed_digit_loop (pred fuel) (w / 10) (sum + w mod 10).
Proof.
  intros fuel w sum Hfuel Hw.
  destruct fuel as [| fuel'].
  - contradiction Hfuel. reflexivity.
  - simpl. destruct (w <? 10) eqn:Hlt.
    + apply Z.ltb_lt in Hlt. lia.
    + reflexivity.
Qed.

Lemma signed_digit_loop_exit : forall (fuel : nat) (w sum : Z),
  0 <= w < 10 ->
  signed_digit_loop fuel w sum = sum - w.
Proof.
  intros fuel w sum Hw.
  destruct fuel; simpl.
  - reflexivity.
  - destruct (w <? 10) eqn:Hlt.
    + reflexivity.
    + apply Z.ltb_ge in Hlt. lia.
Qed.

Lemma INT_MAX_lt_pow10_11 : 2147483647 < 10 ^ 11.
Proof.
  lia.
Qed.

Lemma digit_scan_state_init : forall (original : Z),
  0 <= original <= 2147483647 ->
  digit_scan_state original original 0.
Proof.
  intros original Horig.
  unfold digit_scan_state. split; [lia|].
  exists 11%nat.
  repeat split; try lia; try apply INT_MAX_lt_pow10_11; try reflexivity.
Qed.

Lemma digit_scan_state_step : forall (original w sum : Z),
  digit_scan_state original w sum ->
  w >= 10 ->
  digit_scan_state original (Z.quot w 10) (sum + Z.rem w 10).
Proof.
  intros original w sum Hstate Hw.
  unfold digit_scan_state in Hstate.
  destruct Hstate as [Horig [fuel Hfuel]].
  destruct Hfuel as [Hcur [Hpow [Hsum [Hbound Heq]]]].
  assert (Hfuel_pos : fuel <> 0%nat).
  { destruct fuel; [exfalso; lia|auto]. }
  destruct fuel as [| fuel']; [contradiction Hfuel_pos; reflexivity |].
  assert (Hmod : w mod 10 + w / 10 <= w).
  { pose proof (Z.div_mod w 10 ltac:(lia)).
    pose proof (Z.mod_pos_bound w 10 ltac:(lia)).
    nia. }
  unfold digit_scan_state. split; [lia|].
  exists fuel'.
  repeat split.
  - rewrite Z.quot_div_nonneg by lia. apply Z.div_pos; lia.
  - rewrite Z.quot_div_nonneg by lia. apply Z.div_le_upper_bound; lia.
  - rewrite Z.quot_div_nonneg by lia. rewrite Nat2Z.inj_succ in Hpow. rewrite Z.pow_succ_r in Hpow by lia.
    apply Z.div_lt_upper_bound; [lia|].
    nia.
  - rewrite Z.rem_mod_nonneg by lia. apply Z.add_nonneg_nonneg; [exact Hsum | apply Z.mod_pos_bound; lia].
  - rewrite Z.quot_div_nonneg by lia. rewrite Z.rem_mod_nonneg by lia.
    rewrite <- Z.add_assoc. apply Z.le_trans with (m := sum + w).
    + apply -> Z.add_le_mono_l. exact Hmod.
    + exact Hbound.
  - rewrite Z.quot_div_nonneg by lia. rewrite Z.rem_mod_nonneg by lia.
    rewrite <- signed_digit_loop_unroll with (fuel := S fuel'); auto.
Qed.

Lemma digit_scan_state_exit : forall (original w sum : Z),
  digit_scan_state original w sum ->
  w < 10 ->
  sum - w = signed_digit_loop 11 original 0.
Proof.
  intros original w sum Hstate Hw.
  unfold digit_scan_state in Hstate.
  destruct Hstate as [Horig [fuel Hfuel]].
  destruct Hfuel as [Hcur [Hpow [Hsum [Hbound Heq]]]].
  rewrite <- Heq.
  rewrite signed_digit_loop_exit by lia.
  reflexivity.
Qed.

Lemma sum_digits_nonpos : forall (z : Z),
  z <= 0 ->
  sum_digits z = signed_digit_loop 11 (Z.abs z) 0.
Proof.
  intros z Hz.
  unfold sum_digits. destruct (z >? 0) eqn:Hgt.
  - apply Z.gtb_lt in Hgt. lia.
  - reflexivity.
Qed.

(* Array splitting helper *)

Lemma IntArray_full_split_i : forall (p : Z) (n : Z) (l : list Z) (i : Z),
  0 <= i < n ->
  n = Zlength l ->
  IntArray.full p n l |--
    ((p + i * sizeof(INT)) # Int |-> Znth i l 0) **
    IntArray.missing_i p i 0 n l.
Proof.
  intros p n l i Hi Hn.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial. lia.
  - reflexivity.
Qed.

(* Safety witness proofs *)

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: match goal with
       | [ H : count_nums_prefix _ _ _ |- _ ] =>
           pose proof (count_nums_prefix_num_bound _ _ _ H);
           pose proof (count_nums_prefix_num_nonneg _ _ _ H)
       end;
     lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: match goal with
       | [ H : digit_scan_state _ _ _ |- _ ] =>
           unfold digit_scan_state in H;
           destruct H as [Horig [fuel Hfuel]];
           destruct Hfuel as [Hcur [Hpow [Hsum [Hbound Heq]]]];
           pose proof (Z.rem_nonneg w 10 ltac:(lia) ltac:(lia));
           pose proof (Z.rem_le w 10 ltac:(lia) ltac:(lia))
       end;
     lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: match goal with
       | [ H : digit_scan_state _ _ _ |- _ ] =>
           unfold digit_scan_state in H;
           destruct H as [Horig [fuel Hfuel]];
           destruct Hfuel as [Hcur [Hpow [Hsum [Hbound Heq]]]]
       end;
     lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: match goal with
       | [ H : count_nums_prefix _ _ _ |- _ ] =>
           pose proof (count_nums_prefix_num_bound _ _ _ H);
           pose proof (count_nums_prefix_num_nonneg _ _ _ H)
       end;
     lia.
Qed.

(* Witness proofs *)

Ltac use_count_nums_prefix :=
  match goal with
  | [ H : count_nums_prefix ?i ?l ?num |- _ ] =>
      unfold count_nums_prefix in H; destruct H as [Hi Hcount]
  end.

Ltac prove_count_nums_prefix_step :=
  use_count_nums_prefix;
  unfold count_nums_prefix; split; [lia|];
  rewrite count_nums_impl_sublist_S by lia.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + assumption.
    + assumption.
    + unfold count_nums_prefix. split; [lia|].
      rewrite sublist_0_0_nil, count_nums_impl_nil. lia.
    + assumption.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  Exists (Zabs (Znth i input_l 0)).
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    all: try assumption; try reflexivity; try lia.
    all: try (match goal with
              | [ |- digit_scan_state _ _ _ ] =>
                  rewrite H; apply digit_scan_state_init;
                  split; [apply Z.abs_nonneg |];
                  assert (Hrange : INT_MIN < Znth i input_l 0 <= INT_MAX)
                    by (match goal with
                        | [ Hc : count_nums_int_range _ |- _ ] => apply Hc; lia
                        end);
                  lia
              | [ Hp : count_nums_prefix _ _ ?num |- ?num >= 0 ] =>
                  unfold count_nums_prefix in Hp; destruct Hp as [_ Hcount];
                  rewrite Hcount; apply Z.le_ge; apply count_nums_impl_nonneg
              end; try lia).
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  Exists original_2.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    all: try assumption; try (exact H1); try (apply digit_scan_state_step; auto); try lia.
    all: try (match goal with
              | [ Hp : count_nums_prefix _ _ ?num |- ?num >= 0 ] =>
                  unfold count_nums_prefix in Hp; destruct Hp as [_ Hcount];
                  rewrite Hcount; apply Z.le_ge; apply count_nums_impl_nonneg
              end; try lia).
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_1 : p108_count_nums_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    all: try lia; try assumption.
    all: try (prove_count_nums_prefix_step;
              rewrite <- Hcount;
              assert (Hsd : sum_digits (Znth i input_l 0) = 1)
                by (unfold sum_digits; destruct (Z.gtb_spec (Znth i input_l 0) 0); lia);
              rewrite Hsd;
              destruct (Z.gtb_spec 1 0); lia).
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_2 : p108_count_nums_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    all: try lia; try assumption.
    all: try (prove_count_nums_prefix_step;
              rewrite <- Hcount;
              assert (Hexit : sum - w = signed_digit_loop 11 original 0)
                by (apply digit_scan_state_exit; auto);
              rewrite H2 in Hexit;
              rewrite sum_digits_nonpos by lia;
              rewrite <- Hexit;
              destruct (Z.gtb_spec (sum - w) 0); lia).
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_3 : p108_count_nums_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    all: try lia; try assumption.
    all: try (prove_count_nums_prefix_step;
              rewrite <- Hcount;
              assert (Hexit : sum - w = signed_digit_loop 11 original 0)
                by (apply digit_scan_state_exit; auto);
              rewrite H2 in Hexit;
              rewrite sum_digits_nonpos by lia;
              rewrite <- Hexit;
              destruct (Z.gtb_spec (sum - w) 0); lia).
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    unfold problem_108_spec.
    use_count_nums_prefix.
    assert (Hi_eq : i = n_size_pre) by lia.
    replace i with (Zlength input_l) in Hcount
      by (rewrite Hi_eq; match goal with [H : n_size_pre = Zlength input_l |- _] => rewrite H; reflexivity end).
    rewrite count_nums_impl_sublist_full in Hcount.
    lia.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: try (match goal with
            | [ H : count_nums_int_range _ |- _ ] =>
                unfold count_nums_int_range in H; apply H; lia
            end; try lia).
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_aux : p108_count_nums_partial_solve_wit_3_aux.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    all: try (match goal with
              | [ H : count_nums_int_range _ |- _ ] =>
                  unfold count_nums_int_range in H; apply H; lia
              end; try lia).
    all: try assumption; try lia.
Qed.


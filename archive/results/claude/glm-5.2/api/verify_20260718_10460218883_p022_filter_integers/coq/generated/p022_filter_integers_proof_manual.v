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
From SimpleC.EE.CAV.verify_20260718_10460218883_p022_filter_integers Require Import p022_filter_integers_goal.
From SimpleC.EE.CAV.verify_20260718_10460218883_p022_filter_integers Require Import p022_filter_integers_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p022_filter_integers.
Local Open Scope sac.

(* ===== helper lemmas ===== *)

Lemma firstn_ext_nat_local : forall (l : list Z) (n : nat),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ nth n l 0 :: nil.
Proof.
  induction l as [|a l' IHl]; intros n H.
  - simpl in H. exfalso. lia.
  - destruct n as [|n'].
    + reflexivity.
    + assert (Hn' : (n' < length l')%nat) by (simpl in H; lia).
      change (firstn (S (S n')) (a :: l')) with (a :: firstn (S n') l').
      change (firstn (S n') (a :: l')) with (a :: firstn n' l').
      change (nth (S n') (a :: l') 0) with (nth n' l' 0).
      rewrite (IHl n' Hn'). reflexivity.
Qed.

Lemma firstn_ext_local : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ Znth i l 0 :: nil.
Proof.
  intros l i [Hge Hlt].
  assert (Hsucc : Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z.add_1_r. apply Z2Nat.inj_succ. exact Hge. }
  rewrite Hsucc.
  assert (Hn : (Z.to_nat i < length l)%nat).
  { rewrite <- (Nat2Z.id (length l)).
    apply Z2Nat.inj_lt.
    - exact Hge.
    - lia.
    - rewrite <- Zlength_correct. exact Hlt. }
  rewrite (firstn_ext_nat_local l (Z.to_nat i) Hn).
  reflexivity.
Qed.

Lemma filter_integer_payloads_app_local :
  forall (l1 l2 : list Z) (t v : Z),
    length l1 = length l2 ->
    filter_integer_payloads (l1 ++ t :: nil) (l2 ++ v :: nil) =
      filter_integer_payloads l1 l2 ++ (if Z.eqb t 0 then v :: nil else nil).
Proof.
  induction l1 as [|a l1' IHl1]; intros l2 t v Hlen.
  - destruct l2 as [|b l2'].
    + simpl. reflexivity.
    + simpl in Hlen. discriminate.
  - destruct l2 as [|b l2'].
    + simpl in Hlen. discriminate.
    + injection Hlen as Hlen.
      simpl.
      destruct (Z.eqb a 0) eqn:E.
      * simpl. rewrite (IHl1 l2' t v Hlen). reflexivity.
      * simpl. rewrite (IHl1 l2' t v Hlen). reflexivity.
Qed.

Lemma problem_22_prefix_step_int_local :
  forall (tags values : list Z) (i : Z) (output : list Z),
    0 <= i < Zlength tags ->
    Zlength tags = Zlength values ->
    Znth i tags 0 = 0 ->
    problem_22_prefix_c tags values i output ->
    problem_22_prefix_c tags values (i + 1) (output ++ Znth i values 0 :: nil).
Proof.
  intros tags values i output Hi Hlen Htag Hp.
  unfold problem_22_prefix_c in *.
  rewrite Hp.
  assert (Hiv : 0 <= i < Zlength values) by (rewrite <- Hlen; lia).
  rewrite (firstn_ext_local tags i Hi).
  rewrite (firstn_ext_local values i Hiv).
  assert (Hltv : length tags = length values).
  { pose proof Hlen as H. rewrite !Zlength_correct in H. apply Nat2Z.inj in H. exact H. }
  assert (Hftlen : length (firstn (Z.to_nat i) tags) = length (firstn (Z.to_nat i) values)).
  { rewrite !length_firstn. rewrite Hltv. reflexivity. }
  rewrite (filter_integer_payloads_app_local (firstn (Z.to_nat i) tags) (firstn (Z.to_nat i) values) (Znth i tags 0) (Znth i values 0) Hftlen).
  rewrite Htag. reflexivity.
Qed.

Lemma problem_22_prefix_step_skip_local :
  forall (tags values : list Z) (i : Z) (output : list Z),
    0 <= i < Zlength tags ->
    Zlength tags = Zlength values ->
    Znth i tags 0 <> 0 ->
    problem_22_prefix_c tags values i output ->
    problem_22_prefix_c tags values (i + 1) output.
Proof.
  intros tags values i output Hi Hlen Htag Hp.
  unfold problem_22_prefix_c in *.
  rewrite Hp.
  assert (Hiv : 0 <= i < Zlength values) by (rewrite <- Hlen; lia).
  rewrite (firstn_ext_local tags i Hi).
  rewrite (firstn_ext_local values i Hiv).
  assert (Hltv : length tags = length values).
  { pose proof Hlen as H. rewrite !Zlength_correct in H. apply Nat2Z.inj in H. exact H. }
  assert (Hftlen : length (firstn (Z.to_nat i) tags) = length (firstn (Z.to_nat i) values)).
  { rewrite !length_firstn. rewrite Hltv. reflexivity. }
  rewrite (filter_integer_payloads_app_local (firstn (Z.to_nat i) tags) (firstn (Z.to_nat i) values) (Znth i tags 0) (Znth i values 0) Hftlen).
  assert (Hf : Z.eqb (Znth i tags 0) 0 = false).
  { destruct (Z.eqb (Znth i tags 0) 0) eqn:E; [ apply Z.eqb_eq in E; lia | reflexivity ]. }
  rewrite Hf. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma problem_22_prefix_to_spec_local :
  forall (tags values : list Z) (i : Z) (output : list Z),
    Zlength tags = Zlength values ->
    i = Zlength tags ->
    problem_22_prefix_c tags values i output ->
    problem_22_spec_c tags values output.
Proof.
  intros tags values i output Hlen Hi Hp.
  unfold problem_22_spec_c. unfold problem_22_prefix_c in Hp.
  rewrite Hp.
  assert (Hi2 : i = Zlength values) by lia.
  assert (Hit : Z.to_nat i = length tags).
  { rewrite Hi. rewrite Zlength_correct. apply Nat2Z.id. }
  assert (Hiv : Z.to_nat i = length values).
  { rewrite Hi2. rewrite Zlength_correct. apply Nat2Z.id. }
  assert (Hft : firstn (Z.to_nat i) tags = tags) by (rewrite Hit; apply firstn_all).
  assert (Hfv : firstn (Z.to_nat i) values = values) by (rewrite Hiv; apply firstn_all).
  rewrite Hft, Hfv. reflexivity.
Qed.

(* ===== witness proofs ===== *)

Lemma proof_of_filter_integers_entail_wit_1_split_goal_1 : filter_integers_entail_wit_1_split_goal_1.
Proof.
  unfold filter_integers_entail_wit_1_split_goal_1. intros.
  unfold problem_22_prefix_c. simpl. reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_1_split_goal_2 : filter_integers_entail_wit_1_split_goal_2.
Proof.
  unfold filter_integers_entail_wit_1_split_goal_2. intros. reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_1 : filter_integers_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 values_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 values_size_pre).
    cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
  - split_pures; dump_pre_spatial;
      first [ exact PreH3 | exact PreH1 | exact PreH4 | exact PreH6 | exact PreH7 | lia | reflexivity ].
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1_split_goal_1 : filter_integers_entail_wit_2_1_split_goal_1.
Proof.
  unfold filter_integers_entail_wit_2_1_split_goal_1. intros.
  apply (problem_22_prefix_step_int_local tags values i output_2).
  - split; lia.
  - lia.
  - exact PreH1.
  - exact PreH12.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1_split_goal_2 : filter_integers_entail_wit_2_1_split_goal_2.
Proof.
  unfold filter_integers_entail_wit_2_1_split_goal_2. intros.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1 : filter_integers_entail_wit_2_1.
Proof.
  pre_process.
  Exists (output_2 ++ Znth i values 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel (IntArray.seg data 0 (output_size + 1) (output_2 ++ Znth i values 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) values_size_pre).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
  - split_pures.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH7.
    + dump_pre_spatial; exact PreH8.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + dump_pre_spatial; apply (problem_22_prefix_step_int_local tags values i output_2).
      * split; lia.
      * lia.
      * exact PreH1.
      * exact PreH12.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2_split_goal_1 : filter_integers_entail_wit_2_2_split_goal_1.
Proof.
  unfold filter_integers_entail_wit_2_2_split_goal_1. intros.
  apply (problem_22_prefix_step_skip_local tags values i output_2).
  - split; lia.
  - lia.
  - exact PreH1.
  - exact PreH12.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2 : filter_integers_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_2.
  split_pure_spatial.
  - cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel (IntArray.seg data 0 output_size output_2).
    cancel (IntArray.undef_seg data output_size values_size_pre).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
  - split_pures.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH7.
    + dump_pre_spatial; exact PreH8.
    + dump_pre_spatial; exact PreH9.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH11.
    + dump_pre_spatial; apply (problem_22_prefix_step_skip_local tags values i output_2).
      * split; lia.
      * lia.
      * exact PreH1.
      * exact PreH12.
Qed.

Lemma proof_of_filter_integers_return_wit_1 : filter_integers_return_wit_1.
Proof.
  pre_process.
  Right.
  Exists output_2. Exists output_size. Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> output_size).
    cancel (IntArray.seg data_2 0 output_size output_2).
    cancel (IntArray.undef_seg data_2 output_size values_size_pre).
  - split_pures.
    + dump_pre_spatial; exact PreH2.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; exact PreH8.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH10.
    + dump_pre_spatial; apply (problem_22_prefix_to_spec_local tags values i output_2).
      * lia.
      * lia.
      * exact PreH11.
Qed.

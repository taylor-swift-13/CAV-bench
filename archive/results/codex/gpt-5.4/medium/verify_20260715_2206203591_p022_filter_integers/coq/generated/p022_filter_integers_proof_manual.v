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
From SimpleC.EE.CAV.verify_20260715_2206203591_p022_filter_integers Require Import p022_filter_integers_goal.
From SimpleC.EE.CAV.verify_20260715_2206203591_p022_filter_integers Require Import p022_filter_integers_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p022_filter_integers.
Local Open Scope sac.

Lemma proof_of_filter_integers_entail_wit_1_split_goal_1 : filter_integers_entail_wit_1_split_goal_1.
Proof.
  intros ? values tags.
  intros.
  unfold problem_22_prefix_c.
  destruct tags; destruct values; reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_1_split_goal_2 : filter_integers_entail_wit_1_split_goal_2.
Proof.
  intros.
  rewrite <- Zlength_nil.
  reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_1 : filter_integers_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 values_size_pre).
  split_pure_spatial.
  - rewrite IntArray.full_empty.
    cancel (IntArray.undef_seg retval_2 0 values_size_pre).
    cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
  - split_pures; dump_pre_spatial; try lia.
    + apply proof_of_filter_integers_entail_wit_1_split_goal_1; auto.
    + apply proof_of_filter_integers_entail_wit_1_split_goal_2; auto.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1_split_goal_1 : filter_integers_entail_wit_2_1_split_goal_1.
Proof.
  intros.
  unfold problem_22_prefix_c in *.
  rewrite PreH13.
  assert (Hsnoc :
    forall ts vs tag val,
      length ts = length vs ->
      filter_integer_payloads (ts ++ tag :: nil) (vs ++ val :: nil) =
      if Z.eqb tag 0
      then filter_integer_payloads ts vs ++ val :: nil
      else filter_integer_payloads ts vs).
  {
    induction ts as [|t ts IH]; intros vs tag val Hlen.
    - destruct vs as [|v vs]; [|discriminate].
      simpl. destruct (Z.eqb tag 0); reflexivity.
    - destruct vs as [|v vs]; [discriminate|].
      simpl in Hlen. inversion Hlen as [Hlen'].
      simpl. destruct (Z.eqb t 0); simpl; rewrite IH by exact Hlen'; reflexivity.
  }
  assert (Htags :
    firstn (Z.to_nat (i + 1)) tags =
    firstn (Z.to_nat i) tags ++ Znth i tags 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite (firstn_skipSn 0 (Z.to_nat i) tags) at 1.
    2: { rewrite Zlength_correct in PreH5. lia. }
    rewrite firstn_app.
    rewrite length_firstn.
    rewrite Zlength_correct in PreH5.
    replace (Nat.min (Z.to_nat i) (length tags)) with (Z.to_nat i) by lia.
    simpl.
    unfold Znth.
    reflexivity.
  }
  assert (Hvals :
    firstn (Z.to_nat (i + 1)) values =
    firstn (Z.to_nat i) values ++ Znth i values 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite (firstn_skipSn 0 (Z.to_nat i) values) at 1.
    2: { rewrite Zlength_correct in PreH6. lia. }
    rewrite firstn_app.
    rewrite length_firstn.
    rewrite Zlength_correct in PreH6.
    replace (Nat.min (Z.to_nat i) (length values)) with (Z.to_nat i) by lia.
    simpl.
    unfold Znth.
    reflexivity.
  }
  rewrite Htags, Hvals.
  rewrite Hsnoc.
  2: {
    rewrite !length_firstn.
    rewrite Zlength_correct in PreH5, PreH6.
    replace (Nat.min (Z.to_nat i) (length tags)) with (Z.to_nat i) by lia.
    replace (Nat.min (Z.to_nat i) (length values)) with (Z.to_nat i) by lia.
    reflexivity.
  }
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1_split_goal_2 : filter_integers_entail_wit_2_1_split_goal_2.
Proof.
  intros.
  rewrite Zlength_app.
  rewrite Zlength_cons.
  rewrite Zlength_nil.
  rewrite PreH12.
  lia.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1 : filter_integers_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app output_2 (cons (Znth i values 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> buf).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full buf (output_size + 1) (app output_2 (cons (Znth i values 0) nil))).
    cancel (IntArray.undef_seg buf (output_size + 1) values_size_pre).
  - split_pures; dump_pre_spatial; try lia.
    + apply proof_of_filter_integers_entail_wit_2_1_split_goal_1; auto.
    + apply proof_of_filter_integers_entail_wit_2_1_split_goal_2; auto.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2_split_goal_1 : filter_integers_entail_wit_2_2_split_goal_1.
Proof.
  intros.
  unfold problem_22_prefix_c in *.
  rewrite PreH13.
  assert (Hsnoc :
    forall ts vs tag val,
      length ts = length vs ->
      filter_integer_payloads (ts ++ tag :: nil) (vs ++ val :: nil) =
      if Z.eqb tag 0
      then filter_integer_payloads ts vs ++ val :: nil
      else filter_integer_payloads ts vs).
  {
    induction ts as [|t ts IH]; intros vs tag val Hlen.
    - destruct vs as [|v vs]; [|discriminate].
      simpl. destruct (Z.eqb tag 0); reflexivity.
    - destruct vs as [|v vs]; [discriminate|].
      simpl in Hlen. inversion Hlen as [Hlen'].
      simpl. destruct (Z.eqb t 0); simpl; rewrite IH by exact Hlen'; reflexivity.
  }
  assert (Htags :
    firstn (Z.to_nat (i + 1)) tags =
    firstn (Z.to_nat i) tags ++ Znth i tags 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite (firstn_skipSn 0 (Z.to_nat i) tags) at 1.
    2: { rewrite Zlength_correct in PreH5. lia. }
    rewrite firstn_app.
    rewrite length_firstn.
    rewrite Zlength_correct in PreH5.
    replace (Nat.min (Z.to_nat i) (length tags)) with (Z.to_nat i) by lia.
    simpl.
    unfold Znth.
    reflexivity.
  }
  assert (Hvals :
    firstn (Z.to_nat (i + 1)) values =
    firstn (Z.to_nat i) values ++ Znth i values 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite (firstn_skipSn 0 (Z.to_nat i) values) at 1.
    2: { rewrite Zlength_correct in PreH6. lia. }
    rewrite firstn_app.
    rewrite length_firstn.
    rewrite Zlength_correct in PreH6.
    replace (Nat.min (Z.to_nat i) (length values)) with (Z.to_nat i) by lia.
    simpl.
    unfold Znth.
    reflexivity.
  }
  rewrite Htags, Hvals.
  rewrite Hsnoc.
  2: {
    rewrite !length_firstn.
    rewrite Zlength_correct in PreH5, PreH6.
    replace (Nat.min (Z.to_nat i) (length tags)) with (Z.to_nat i) by lia.
    replace (Nat.min (Z.to_nat i) (length values)) with (Z.to_nat i) by lia.
    reflexivity.
  }
  apply Z.eqb_neq in PreH1.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2 : filter_integers_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_2.
  split_pure_spatial.
  - cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> buf).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full buf output_size output_2).
    cancel (IntArray.undef_seg buf output_size values_size_pre).
  - split_pures; dump_pre_spatial; try lia.
    + apply proof_of_filter_integers_entail_wit_2_2_split_goal_1; auto.
Qed.

Lemma proof_of_filter_integers_return_wit_1 : filter_integers_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = values_size_pre) by lia.
  subst i.
  right.
  Exists output_2, output_size, buf.
  split_pure_spatial.
  - sep_apply IntArray.full_to_seg.
    cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> buf).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size).
    cancel (IntArray.seg buf 0 output_size output_2).
    cancel (IntArray.undef_seg buf output_size values_size_pre).
  - split_pures; dump_pre_spatial; try lia.
    + unfold problem_22_spec_c, problem_22_prefix_c in *.
      rewrite PreH12.
      rewrite firstn_all2 by (rewrite Zlength_correct in PreH4; lia).
      rewrite firstn_all2 by (rewrite Zlength_correct in PreH5; lia).
      reflexivity.
Qed.

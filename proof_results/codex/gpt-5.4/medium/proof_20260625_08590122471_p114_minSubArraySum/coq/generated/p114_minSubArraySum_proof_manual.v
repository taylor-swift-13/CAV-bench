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
From SimpleC.EE.CAV.proof_20260625_08590122471_p114_minSubArraySum Require Import p114_minSubArraySum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p114_minSubArraySum.
Local Open Scope sac.

Lemma proof_of_p114_minSubArraySum_safety_wit_5 : p114_minSubArraySum_safety_wit_5.
Proof.
  pre_process.
  destruct H5 as [_ [Hsum _]].
  split_pures.
  - dump_pre_spatial.
    subst current.
    pose proof (Hsum i) as Hr.
    specialize (Hr ltac:(lia)).
    unfold LLONG_MIN, LLONG_MAX in Hr.
    lia.
  - dump_pre_spatial.
    subst current.
    pose proof (Hsum i) as Hr.
    specialize (Hr ltac:(lia)).
    unfold LLONG_MIN, LLONG_MAX in Hr.
    lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_1 : p114_minSubArraySum_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hstep_suffix : forall j l,
    1 <= j ->
    min_suffix_prefix (j + 1) l =
    (if Z.ltb (min_suffix_prefix j l) 0
     then min_suffix_prefix j l + Znth j l 0
     else Znth j l 0)).
  {
    intros j l Hj.
    unfold min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  assert (Hstep_sub : forall j l,
    1 <= j ->
    min_subarray_prefix (j + 1) l =
    let cur := if Z.ltb (min_suffix_prefix j l) 0
               then min_suffix_prefix j l + Znth j l 0
               else Znth j l 0 in
    if Z.ltb cur (min_subarray_prefix j l) then cur else min_subarray_prefix j l).
  {
    intros j l Hj.
    unfold min_subarray_prefix, min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  split_pure_spatial.
  - cancel (long_array_strategy_goal.LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst current.
      rewrite Hstep_suffix by lia.
      destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
      * reflexivity.
      * apply Z.ltb_ge in Hcmp.
        lia.
    + dump_pre_spatial.
      subst current min.
      rewrite Hstep_sub by lia.
      set (cur := if Z.ltb (min_suffix_prefix i nums_l) 0
                  then min_suffix_prefix i nums_l + Znth i nums_l 0
                  else Znth i nums_l 0).
      assert (Hcur : cur = min_suffix_prefix i nums_l + Znth i nums_l 0).
      {
        unfold cur.
        destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
        - reflexivity.
        - apply Z.ltb_ge in Hcmp.
          lia.
      }
      rewrite Hcur.
      destruct (Z.ltb cur (min_subarray_prefix i nums_l)) eqn:Hcmp2.
      * rewrite Hcur in Hcmp2.
        simpl in Hcmp2 |- *.
        rewrite Hcmp2.
        reflexivity.
      * apply Z.ltb_ge in Hcmp2.
        lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_2 : p114_minSubArraySum_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hstep_suffix : forall j l,
    1 <= j ->
    min_suffix_prefix (j + 1) l =
    (if Z.ltb (min_suffix_prefix j l) 0
     then min_suffix_prefix j l + Znth j l 0
     else Znth j l 0)).
  {
    intros j l Hj.
    unfold min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  assert (Hstep_sub : forall j l,
    1 <= j ->
    min_subarray_prefix (j + 1) l =
    let cur := if Z.ltb (min_suffix_prefix j l) 0
               then min_suffix_prefix j l + Znth j l 0
               else Znth j l 0 in
    if Z.ltb cur (min_subarray_prefix j l) then cur else min_subarray_prefix j l).
  {
    intros j l Hj.
    unfold min_subarray_prefix, min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  split_pure_spatial.
  - cancel (long_array_strategy_goal.LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst current.
      rewrite Hstep_suffix by lia.
      destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
      * apply Z.ltb_lt in Hcmp.
        lia.
      * reflexivity.
    + dump_pre_spatial.
      subst current min.
      rewrite Hstep_sub by lia.
      set (cur := if Z.ltb (min_suffix_prefix i nums_l) 0
                  then min_suffix_prefix i nums_l + Znth i nums_l 0
                  else Znth i nums_l 0).
      assert (Hcur : cur = Znth i nums_l 0).
      {
        unfold cur.
        destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
        - apply Z.ltb_lt in Hcmp.
          lia.
        - reflexivity.
      }
      rewrite Hcur.
      destruct (Z.ltb cur (min_subarray_prefix i nums_l)) eqn:Hcmp2.
      * rewrite Hcur in Hcmp2.
        simpl in Hcmp2 |- *.
        rewrite Hcmp2.
        reflexivity.
      * apply Z.ltb_ge in Hcmp2.
        lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_3 : p114_minSubArraySum_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hstep_suffix : forall j l,
    1 <= j ->
    min_suffix_prefix (j + 1) l =
    (if Z.ltb (min_suffix_prefix j l) 0
     then min_suffix_prefix j l + Znth j l 0
     else Znth j l 0)).
  {
    intros j l Hj.
    unfold min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  assert (Hstep_sub : forall j l,
    1 <= j ->
    min_subarray_prefix (j + 1) l =
    let cur := if Z.ltb (min_suffix_prefix j l) 0
               then min_suffix_prefix j l + Znth j l 0
               else Znth j l 0 in
    if Z.ltb cur (min_subarray_prefix j l) then cur else min_subarray_prefix j l).
  {
    intros j l Hj.
    unfold min_subarray_prefix, min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  split_pure_spatial.
  - cancel (long_array_strategy_goal.LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst current.
      rewrite Hstep_suffix by lia.
      destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
      * apply Z.ltb_lt in Hcmp.
        lia.
      * reflexivity.
    + dump_pre_spatial.
      subst current min.
      rewrite Hstep_sub by lia.
      set (cur := if Z.ltb (min_suffix_prefix i nums_l) 0
                  then min_suffix_prefix i nums_l + Znth i nums_l 0
                  else Znth i nums_l 0).
      assert (Hcur : cur = Znth i nums_l 0).
      {
        unfold cur.
        destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
        - apply Z.ltb_lt in Hcmp.
          lia.
        - reflexivity.
      }
      rewrite Hcur.
      destruct (Z.ltb cur (min_subarray_prefix i nums_l)) eqn:Hcmp2.
      * apply Z.ltb_lt in Hcmp2.
        lia.
      * rewrite Hcur in Hcmp2.
        simpl in Hcmp2 |- *.
        rewrite Hcmp2.
        reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_2_4 : p114_minSubArraySum_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hstep_suffix : forall j l,
    1 <= j ->
    min_suffix_prefix (j + 1) l =
    (if Z.ltb (min_suffix_prefix j l) 0
     then min_suffix_prefix j l + Znth j l 0
     else Znth j l 0)).
  {
    intros j l Hj.
    unfold min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  assert (Hstep_sub : forall j l,
    1 <= j ->
    min_subarray_prefix (j + 1) l =
    let cur := if Z.ltb (min_suffix_prefix j l) 0
               then min_suffix_prefix j l + Znth j l 0
               else Znth j l 0 in
    if Z.ltb cur (min_subarray_prefix j l) then cur else min_subarray_prefix j l).
  {
    intros j l Hj.
    unfold min_subarray_prefix, min_suffix_prefix.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    destruct (Z.to_nat j) eqn:Ej.
    - apply (f_equal Z.of_nat) in Ej.
      rewrite Z2Nat.id in Ej by lia.
      lia.
    - simpl.
      assert (Hz : j = Z.of_nat (S n)) by lia.
      rewrite Hz.
      reflexivity.
  }
  split_pure_spatial.
  - cancel (long_array_strategy_goal.LongArray.full nums_pre nums_size_pre nums_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst current.
      rewrite Hstep_suffix by lia.
      destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
      * reflexivity.
      * apply Z.ltb_ge in Hcmp.
        lia.
    + dump_pre_spatial.
      subst current min.
      rewrite Hstep_sub by lia.
      set (cur := if Z.ltb (min_suffix_prefix i nums_l) 0
                  then min_suffix_prefix i nums_l + Znth i nums_l 0
                  else Znth i nums_l 0).
      assert (Hcur : cur = min_suffix_prefix i nums_l + Znth i nums_l 0).
      {
        unfold cur.
        destruct (Z.ltb (min_suffix_prefix i nums_l) 0) eqn:Hcmp.
        - reflexivity.
        - apply Z.ltb_ge in Hcmp.
          lia.
      }
      rewrite Hcur.
      destruct (Z.ltb cur (min_subarray_prefix i nums_l)) eqn:Hcmp2.
      * apply Z.ltb_lt in Hcmp2.
        lia.
      * rewrite Hcur in Hcmp2.
        simpl in Hcmp2 |- *.
        rewrite Hcmp2.
        reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Proof. Admitted. 

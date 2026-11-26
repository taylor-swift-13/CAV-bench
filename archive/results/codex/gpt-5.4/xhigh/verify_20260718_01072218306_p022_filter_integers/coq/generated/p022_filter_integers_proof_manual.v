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
From SimpleC.EE.CAV.verify_20260718_01072218306_p022_filter_integers Require Import p022_filter_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p022_filter_integers.
Local Open Scope sac.

Lemma proof_of_filter_integers_entail_wit_1 : filter_integers_entail_wit_1.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1 : filter_integers_entail_wit_2_1.
Proof.
  right.
  pre_process.
  assert (
    Happend :
      forall ts vs v,
        length ts = length vs ->
        filter_integer_payloads (ts ++ 0 :: nil) (vs ++ v :: nil) =
        filter_integer_payloads ts vs ++ v :: nil
  ).
  {
    intros ts.
    induction ts as [|t ts IH]; intros vs v Hlen.
    - destruct vs as [|w vs]; inversion Hlen; reflexivity.
    - destruct vs as [|w vs]; inversion Hlen; subst.
      simpl.
      destruct (Z.eqb t) eqn:Ht.
      + simpl. f_equal. apply IH. assumption.
      + apply IH. assumption.
  }
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_22_prefix_c in PreH15 |- *.
      change (firstn (Z.to_nat i) tags) with (sublist 0 i tags) in PreH15.
      change (firstn (Z.to_nat i) values) with (sublist 0 i values) in PreH15.
      change (firstn (Z.to_nat (i + 1)) tags) with (sublist 0 (i + 1) tags).
      change (firstn (Z.to_nat (i + 1)) values) with (sublist 0 (i + 1) values).
      rewrite (sublist_split 0 (i + 1) i tags) by lia.
      rewrite (sublist_split 0 (i + 1) i values) by lia.
      rewrite (sublist_single 0 i tags) by lia.
      rewrite (sublist_single 0 i values) by lia.
      rewrite PreH15.
      rewrite PreH1.
      symmetry.
      apply Happend.
      rewrite !sublist_length by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH14.
      lia.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2 : filter_integers_entail_wit_2_2.
Proof.
  right.
  pre_process.
  assert (
    Hskip :
      forall ts vs tag v,
        length ts = length vs ->
        tag <> 0 ->
        filter_integer_payloads (ts ++ tag :: nil) (vs ++ v :: nil) =
        filter_integer_payloads ts vs
  ).
  {
    intros ts.
    induction ts as [|t ts IH]; intros vs tag v Hlen Hneq.
    - destruct vs as [|w vs]; inversion Hlen; subst.
      simpl.
      destruct (Z.eqb_spec tag 0).
      + contradiction.
      + reflexivity.
    - destruct vs as [|w vs]; inversion Hlen; subst.
      simpl.
      destruct (Z.eqb t) eqn:Ht.
      + simpl. f_equal. apply IH; assumption.
      + apply IH; assumption.
  }
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_22_prefix_c in PreH15 |- *.
    change (firstn (Z.to_nat i) tags) with (sublist 0 i tags) in PreH15.
    change (firstn (Z.to_nat i) values) with (sublist 0 i values) in PreH15.
    change (firstn (Z.to_nat (i + 1)) tags) with (sublist 0 (i + 1) tags).
    change (firstn (Z.to_nat (i + 1)) values) with (sublist 0 (i + 1) values).
    rewrite (sublist_split 0 (i + 1) i tags) by lia.
    rewrite (sublist_split 0 (i + 1) i values) by lia.
    rewrite (sublist_single 0 i tags) by lia.
    rewrite (sublist_single 0 i values) by lia.
    rewrite PreH15.
    symmetry.
    apply Hskip.
    - rewrite !sublist_length by lia.
      reflexivity.
    - exact PreH1.
Qed.

Lemma proof_of_filter_integers_return_wit_1 : filter_integers_return_wit_1.
Proof.
  pre_process.
  Right.
  Exists output_2 output_size data_2.
  split_pure_spatial.
  - cancel (IntArray.full types_pre values_size_pre tags).
    cancel (IntArray.full int_values_pre values_size_pre values).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size).
    cancel (IntArray.seg data_2 0 output_size output_2).
    cancel (IntArray.undef_seg data_2 output_size values_size_pre).
  - dump_pre_spatial.
    assert (Hi : i = values_size_pre) by lia.
    subst i.
    repeat split; try lia; try assumption.
    + exact PreH13.
    + unfold problem_22_spec_c.
      unfold problem_22_prefix_c in PreH14.
      rewrite PreH14.
      rewrite firstn_all2 by (rewrite Zlength_correct in PreH6; lia).
      rewrite firstn_all2 by (rewrite Zlength_correct in PreH7; lia).
      reflexivity.
Qed.

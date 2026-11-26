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
From SimpleC.EE.CAV.verify_20260614_08385727524_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  pre_process.
  sep_apply IntArray.full_to_seg.
  rewrite IntArray.undef_seg_empty.
  entailer!.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  pre_process.
  Exists sorted_l_2.
  entailer!.
  - assert (Hlen : Zlength sorted_full_l = lst_size_pre) by lia.
    rewrite <- H1.
    rewrite <- Hlen.
    rewrite sublist_self; [entailer! |].
    lia.
  - unfold no_distinct_prefix. intros k [Hk1 Hk2]. lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Proof.
  pre_process.
  Exists sorted_l_2.
  entailer!.
  - assert (Hbounds : 1 <= i < Zlength sorted_l_2) by lia.
    apply prefix_eq_extend with (i := i) (l := sorted_l_2); auto.
    all: lia.
  - assert (Hbounds : 1 <= i < Zlength sorted_l_2) by lia.
    apply no_distinct_prefix_extend with (i := i) (l := sorted_l_2); auto.
    all: lia.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Proof.
  pre_process.
  Exists sorted_l.
  entailer!.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  apply problem_90_spec_minus1.
  apply (all_equal_from_invariant sorted_l input_l lst_size_pre); auto.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  entailer!.
  apply (problem_90_spec_second input_l sorted_l lst_size_pre i); auto.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Proof.
  pre_process.
  Exists input_l.
  entailer!.
  apply problem_90_spec_minus1.
  apply all_equal_length_le1.
  assert (Hlen : Zlength input_l <= 1) by lia.
  auto.
Qed.

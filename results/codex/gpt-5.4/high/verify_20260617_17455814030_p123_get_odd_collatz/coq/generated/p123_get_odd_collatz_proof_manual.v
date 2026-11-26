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
From SimpleC.EE.CAV.verify_20260617_17455814030_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  Exists (cons 1%Z nil).
  split_pure_spatial; [pre_process |].
  pose proof H1 as Hpre.
  unfold problem_123_pre in Hpre.
  destruct Hpre as [[Hn_pos Hn_bound] Hsafe].
  assert (Hprefix: odd_collatz_prefix n_pre n_pre (cons 1 nil)).
  { constructor; exact Hn_pos. }
  pose proof (Hsafe n_pre (cons 1 nil) Hprefix) as Hstep.
  destruct Hstep as [Hcur [Hnext [Hlen Heven]]].
  split_pures.
  - dump_pre_spatial. exact H1.
  - dump_pre_spatial. exact H0.
  - dump_pre_spatial. exact H.
  - dump_pre_spatial. exact Hn_pos.
  - dump_pre_spatial. exact Hn_bound.
  - dump_pre_spatial. destruct Hnext as [Hnext_pos Hnext_bound]. exact Hnext_pos.
  - dump_pre_spatial. destruct Hnext as [Hnext_pos Hnext_bound]. exact Hnext_bound.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. reflexivity.
  - dump_pre_spatial. exact Hprefix.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_1 : p123_get_odd_collatz_entail_wit_2_1.
Proof.
  pre_process.
  Exists output_l_2.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_2 : p123_get_odd_collatz_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app output_l_2 (cons n nil)).
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
Qed.

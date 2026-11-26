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
From SimpleC.EE.CAV.verify_20260720_19213224793_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p100_make_a_pile.
Local Open Scope sac.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial.
    unfold pile_int_range in H8.
    specialize (H8 i (conj H2 H)).
    lia.
  - dump_pre_spatial.
    unfold pile_int_range in H8.
    specialize (H8 i (conj H2 H)).
    lia.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_4 : p100_make_a_pile_safety_wit_4.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial.
    unfold pile_int_range in H8.
    specialize (H8 i (conj H2 H)).
    lia.
  - dump_pre_spatial.
    unfold pile_int_range in H8.
    specialize (H8 i (conj H2 H)).
    lia.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n_pre).
    cancel (&((retval) # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&((retval) # "<anonymous struct>" ->ₛ "size") # Int |-> n_pre).
  - split_pures; dump_pre_spatial;
      (try assumption; try lia;
       try (match goal with H: n_pre = n0 |- problem_100_pre n_pre => rewrite H; assumption end);
       try (match goal with H: n_pre = n0 |- pile_int_range n_pre => rewrite H; assumption end);
       try (compute; reflexivity); try reflexivity;
       try (intros; lia)).
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists (l_2 ++ (n_pre + 2 * i) :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (l_2 ++ (n_pre + 2 * i) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n_pre).
    cancel (&((out) # "<anonymous struct>" ->ₛ "size") # Int |-> n_pre).
    cancel (&((out) # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures; dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    all: try (intros k Hk;
          destruct (Z_lt_ge_dec k i);
          [ rewrite app_Znth1 by lia; apply H10; lia
          | assert (k = i) by lia; subst k;
            rewrite app_Znth2 by lia; rewrite H9; rewrite Z.sub_diag; simpl; reflexivity ]).
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  Exists l.
  Exists n_pre.
  Exists data_2.
  assert (Hi : i = n_pre) by lia.
  subst i.
  rewrite Hi in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n_pre l).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (n_pre - 0) with n_pre by lia.
  split_pure_spatial.
  - cancel (&(out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&(out # "<anonymous struct>" ->ₛ "size") # Int |-> n_pre).
    cancel (IntArray.full data_2 n_pre l).
  - split_pures; dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try reflexivity.
    all: try (unfold problem_100_spec; split;
              [ lia | split; [ try assumption | intros; apply H10; lia ] ]).
    all: try (unfold make_pile;
            apply (proj2 (list_eq_ext l
              (map (fun j => n_pre + 2 * j) (Zseq 0 (Z.to_nat n_pre))) 0));
            split;
            [ rewrite !Zlength_correct, map_length, Zseq_length; lia
            | intros k Hk;
              rewrite (H10 k) by lia;
              assert (Hlen : Zlength (map (fun j => n_pre + 2 * j)
                                     (Zseq 0 (Z.to_nat n_pre))) = n_pre)
                by (rewrite !Zlength_correct, map_length, Zseq_length; lia);
              assert (Hin : 0 <= k < Zlength (map (fun j => n_pre + 2 * j)
                                             (Zseq 0 (Z.to_nat n_pre))))
                by (rewrite Hlen; lia);
              rewrite (Znth_indep _ _ 0 ((fun j => n_pre + 2 * j) 0) Hin);
              replace ((fun j => n_pre + 2 * j) 0) with n_pre by lia;
              unfold Znth;
              rewrite map_nth;
              rewrite Zseq_nth by (rewrite !Zlength_correct, map_length,
                                          Zseq_length in Hin; lia);
              lia ]).
Qed.

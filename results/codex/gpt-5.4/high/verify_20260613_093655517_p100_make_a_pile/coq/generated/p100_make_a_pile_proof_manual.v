Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_093655517_p100_make_a_pile Require Import p100_make_a_pile_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p100_make_a_pile.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma make_pile_Zlength :
  forall n,
    0 <= n ->
    Zlength (make_pile n) = n.
Proof.
  intros n Hn.
  unfold make_pile.
  rewrite Zlength_correct.
  rewrite length_map.
  rewrite Zseq_length.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma make_pile_Znth :
  forall n i,
    0 <= i < n ->
    Znth i (make_pile n) 0 = n + 2 * i.
Proof.
  intros n i Hi.
  unfold make_pile.
  rewrite (Znth_indep
    (map (fun j => n + 2 * j) (Zseq 0 (Z.to_nat n)))
    i 0 (n + 2 * 0)).
  2: {
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    lia.
  }
  unfold Znth.
  change (n + 2 * 0) with ((fun j => n + 2 * j) 0%Z).
  rewrite map_nth with (d := 0%Z).
  rewrite Zseq_nth.
  2: {
    apply Z2Nat.inj_lt; lia.
  }
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_2 : p100_make_a_pile_safety_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | HrangeP : pile_int_range ?N |- _ =>
        unfold pile_int_range in HrangeP;
        pose proof (HrangeP i) as Hrange;
        assert (0 <= i < N) as Hi by lia;
        specialize (Hrange Hi);
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | HrangeP : pile_int_range ?N |- _ =>
        unfold pile_int_range in HrangeP;
        pose proof (HrangeP i) as Hrange;
        assert (0 <= i < N) as Hi by lia;
        specialize (Hrange Hi);
        lia
    end.
Qed.

Lemma proof_of_p100_make_a_pile_safety_wit_3 : p100_make_a_pile_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | HrangeP : pile_int_range ?N |- _ =>
        unfold pile_int_range in HrangeP;
        pose proof (HrangeP i) as Hrange;
        assert (0 <= i < N) as Hi by lia;
        specialize (Hrange Hi);
        lia
    end.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_1 : p100_make_a_pile_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  change (sublist 0 0 (make_pile n0)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_2 : p100_make_a_pile_entail_wit_2.
Proof.
  pre_process.
  Exists out_data_2.
  replace (sublist 0 (i + 1) (make_pile n0))
    with (sublist 0 i (make_pile n0) ++ (n0 + 2 * i) :: nil).
  2: {
    assert (Hlen : Zlength (make_pile n0) = n0).
    { apply make_pile_Zlength; lia. }
    assert (Hsplit :
      sublist 0 (i + 1) (make_pile n0) =
      sublist 0 i (make_pile n0) ++ sublist i (i + 1) (make_pile n0)).
    {
      apply sublist_split.
      - lia.
      - rewrite Hlen.
        lia.
    }
    rewrite Hsplit.
    assert (Hi_len : 0 <= i < Zlength (make_pile n0)).
    { rewrite Hlen; lia. }
    rewrite (@sublist_single Z 0 i (make_pile n0)) by exact Hi_len.
    rewrite (make_pile_Znth n0 i) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p100_make_a_pile_entail_wit_3 : p100_make_a_pile_entail_wit_3.
Proof.
  pre_process.
  Exists out_data_2.
  assert (Hi : i = n0) by lia.
  subst i.
  assert (Hlen : Zlength (make_pile n0) = n0).
  { apply make_pile_Zlength; lia. }
  rewrite (sublist_self (make_pile n0) n0) by exact (eq_sym Hlen).
  rewrite IntArray.undef_seg_empty.
  entailer!.
Qed.

Lemma proof_of_p100_make_a_pile_return_wit_1 : p100_make_a_pile_return_wit_1.
Proof.
  pre_process.
  subst data_2.
  Exists (make_pile n0) n0 out_data.
  assert (Hlen : Zlength (make_pile n0) = n0).
  { apply make_pile_Zlength. lia. }
  rewrite (sublist_self (make_pile n0) n0) by exact (eq_sym Hlen).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_data 0 n0 (make_pile n0)).
  replace (out_data + 0 * sizeof (INT)) with out_data by lia.
  replace (n0 - 0) with n0 by lia.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Hlen. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_100_spec, problem_100_pre.
      split; [lia |].
      split.
      * apply make_pile_Zlength; lia.
      * intros j Hj.
        apply make_pile_Znth; lia.
Qed.

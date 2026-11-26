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
From SimpleC.EE.CAV.verify_20260614_1436078762_p135_can_arrange Require Import p135_can_arrange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p135_can_arrange.
Local Open Scope sac.

Lemma proof_of_p135_can_arrange_entail_wit_1 : p135_can_arrange_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold can_arrange_prefix, can_arrange_hit.
    split; [lia |].
    split; [lia |].
    split; [left; reflexivity |].
    intros j Hj Hjhit.
    lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2 : p135_can_arrange_entail_wit_2.
Proof.
  pre_process.
  prop_apply (valid_store_int (&( "max" ))).
  Intros.
  pose proof (proj1 H1) as Hrange_int.
  assert (Hmmin : Int.min_signed <= max) by exact (proj1 Hrange_int).
  assert (Hmmax : max <= Int.max_signed) by exact (proj2 Hrange_int).
  split_pure_spatial.
  - normalize; cancel.
  - {
    pose proof H0 as Hpref.
    unfold can_arrange_prefix, can_arrange_hit in H0.
    destruct H0 as [Hrange [Hmax [Hhit Hforall]]].
    split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      replace 2147483647 with Int.max_signed by reflexivity.
      exact Hmmax.
    + dump_pre_spatial.
      replace (-2147483648) with Int.min_signed by reflexivity.
      lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact Hpref.
  }
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_3_1 : p135_can_arrange_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat match goal with
    | H : can_arrange_prefix _ _ _ |- _ =>
        unfold can_arrange_prefix, can_arrange_hit in H;
        destruct H as [Hrange [Hmax [Hhit Hforall]]]
    end.
    unfold can_arrange_prefix, can_arrange_hit.
    split; [dump_pre_spatial; lia |].
    split; [dump_pre_spatial; lia |].
    split.
    + right. split; [lia | exact H].
    + intros j Hj Hjhit.
      destruct (Z.eq_dec j i) as [-> | Hneq].
      * lia.
      * assert (Hjrange : 0 <= j < i) by lia.
        assert (Hjle : j <= max) by (apply Hforall; [exact Hjrange | exact Hjhit]).
        lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_3_2 : p135_can_arrange_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat match goal with
    | H : can_arrange_prefix _ _ _ |- _ =>
        unfold can_arrange_prefix, can_arrange_hit in H;
        destruct H as [Hrange [Hmax [Hhit Hforall]]]
    end.
    unfold can_arrange_prefix, can_arrange_hit.
    repeat split; try lia.
    + exact Hhit.
    + intros j Hj Hjhit.
      destruct (Z.eq_dec j i) as [-> | Hneq].
      * pose proof Hjhit as Hjhit'.
        unfold can_arrange_hit in Hjhit'.
        destruct Hjhit' as [Hj0 Hj1].
        lia.
      * assert (Hjrange : 0 <= j < i) by lia.
        assert (Hjle : j <= max) by (apply Hforall; [exact Hjrange | exact Hjhit]).
        lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - repeat match goal with
    | H : can_arrange_prefix _ _ _ |- _ =>
        unfold can_arrange_prefix, can_arrange_hit in H;
        destruct H as [Hrange [Hmax [Hhit Hforall]]]
    end.
    assert (Hi : i = Zlength input_l) by lia.
    unfold problem_135_spec, can_arrange_hit.
    destruct (Z.eq_dec max (-1)) as [Hneg | Hneg].
    + left.
      split; [lia |].
      intros k Hk.
      pose proof Hk as Hk'.
      unfold can_arrange_hit in Hk'.
      destruct Hk' as [Hk0 Hk1].
      assert (Hkpre : 0 <= k < i) by (rewrite Hi; lia).
      assert (Hkle : k <= max) by (apply Hforall; [exact Hkpre | exact Hk]).
      lia.
    + right.
      exists max.
      split; [reflexivity | split].
      * destruct Hhit as [Hbad | Hhitmax].
        -- lia.
        -- exact Hhitmax.
      * intros j Hj.
        pose proof Hj as Hj'.
        unfold can_arrange_hit in Hj'.
        destruct Hj' as [Hj0 Hj1].
        assert (Hjpre : 0 <= j < i) by (rewrite Hi; lia).
        assert (Hjle : j <= max) by (apply Hforall; [exact Hjpre | exact Hj]).
        lia.
Qed.

Lemma proof_of_p135_can_arrange_partial_solve_wit_1 : p135_can_arrange_partial_solve_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i arr_pre i arr_size_pre input_l 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i arr_pre i 0 arr_size_pre input_l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hcell.
    subst v.
    cancel.
Qed.

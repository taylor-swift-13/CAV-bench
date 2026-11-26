Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_06493124630_p052_below_threshold Require Import p052_below_threshold_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p052_below_threshold.
Local Open Scope sac.

Lemma proof_of_p052_below_threshold_entail_wit_3 : p052_below_threshold_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct Hk as [Hk_lo Hk_hi].
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * exact H.
      * apply H6.
        lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_52_spec.
      simpl.
      split.
      * intro Htrue. reflexivity.
      * intro Htrue.
        assert (Hi : i = l_size_pre) by lia.
        intros k Hk.
        match goal with
        | Hpref : forall k0 : Z, 0 <= k0 < i -> Znth k0 input_l 0 < t_pre |- _ =>
            apply Hpref
        end.
        rewrite Hi.
        rewrite <- Hlen.
        lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_52_spec.
      simpl.
      split.
      * intro Hall.
        pose proof (Hall i) as Hbad.
        rewrite Hlen in Hbad.
        specialize (Hbad ltac:(lia)).
        match goal with
        | Hge : Znth i input_l 0 >= t_pre |- _ => lia
        end.
      * intro Hfalse.
        discriminate Hfalse.
Qed.

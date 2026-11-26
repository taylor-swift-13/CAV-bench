Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_165432820_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_19 : p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  assert (Hcount_nat :
    forall fuel input substring,
      0 <= count_matches_upto_nat fuel input substring <= Z.of_nat fuel).
  {
    induction fuel; intros input substring; simpl.
    - lia.
    - specialize (IHfuel input substring) as [IHlo IHhi].
      destruct (match_at_zb (Z.of_nat fuel) input substring); lia.
  }
  assert (Hcount_bound : 0 <= out <= i).
  {
    match goal with
    | Hout : out = count_matches_upto i l sub |- _ =>
        rewrite Hout;
        unfold count_matches_upto
    end.
    specialize (Hcount_nat (Z.to_nat i) l sub) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    exact Hbound.
  }
  split_pures.
  - dump_pre_spatial.
    destruct Hcount_bound as [_ Hout_hi].
    assert (Hi1 : i + 1 <= n) by lia.
    assert (Hn_bound : n <= Z.pred INT_MAX).
    {
      match goal with
      | Hnlt : n < INT_MAX |- _ =>
          apply (proj1 (Z.lt_le_pred n INT_MAX));
          exact Hnlt
      end.
    }
    eapply Z.le_trans.
    + apply Z.add_le_mono_r. exact Hout_hi.
    + eapply Z.le_trans.
      * exact Hi1.
      * eapply Z.le_trans; [exact Hn_bound | lia].
  - dump_pre_spatial.
    destruct Hcount_bound as [Hout_lo _].
    assert (Hnonneg : 0 <= out + 1) by lia.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 : p018_how_many_times_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
Qed.

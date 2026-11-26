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
From SimpleC.EE.CAV.verify_20260714_22022023775_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260714_22022023775_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p077_iscuber.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  intros x Hx.
  destruct Hx as [Hx0 Hx1].
  destruct (Z_lt_ge_dec x i) as [Hlt | Hge].
  - apply PreH9.
    lia.
  - assert (x = i) by lia.
    subst x.
    lia.
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_77_spec_z.
  split.
  - intros Hnz.
    exfalso.
    apply Hnz.
    reflexivity.
  - intros [x Hx].
    assert (Hcube_abs : Zabs a_pre = Zabs x * Zabs x * Zabs x).
    {
      rewrite Hx.
      rewrite Zabs_Zmult.
      rewrite Zabs_Zmult.
      reflexivity.
    }
    assert (Hxlt : Zabs x < i).
    {
      assert (Habs_nonneg : 0 <= Zabs x) by apply Z.abs_nonneg.
      assert (Hlt : Zabs x * Zabs x * Zabs x < i * i * i) by lia.
      assert (~ (i <= Zabs x)).
      {
        intro Hge.
        assert (Hsq : i * i <= Zabs x * Zabs x).
        {
          apply Z.mul_le_mono_nonneg; lia.
        }
        assert (i * i * i <= Zabs x * Zabs x * Zabs x).
        {
          apply Z.mul_le_mono_nonneg; lia.
        }
        lia.
      }
      lia.
    }
    pose proof (PreH7 (Zabs x)) as Hcontra.
    assert ((0 <= Zabs x) /\ Zabs x < i) as Hrange by lia.
    specialize (Hcontra Hrange).
    rewrite Hcube_abs in Hcontra.
    contradiction.
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_77_spec_z.
  split.
  - intros _.
    destruct (Z_le_gt_dec 0 a_pre) as [Hnonneg | Hneg].
    + exists i.
      rewrite Z.abs_eq in PreH2 by lia.
      lia.
    + exists (- i).
      rewrite Z.abs_neq in PreH2 by lia.
      nia.
  - intros _.
    discriminate.
Qed.

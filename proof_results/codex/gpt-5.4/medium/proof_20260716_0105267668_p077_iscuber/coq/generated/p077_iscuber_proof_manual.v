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
From SimpleC.EE.CAV.proof_20260716_0105267668_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.proof_20260716_0105267668_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  intros k [Hk0 Hk1].
  assert (k < i \/ k = i) as [Hlt | ->] by lia.
  - apply PreH7. lia.
  - rewrite PreH2 in PreH1.
    exact PreH1.
Qed.

Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  pre_process.
  assert (Hno : ~ exists x : Z, a_pre = x * x * x).
  { intros [x Hx].
    assert (Hzabs : Zabs a_pre = Z.abs x * Z.abs x * Z.abs x).
    { rewrite Hx. repeat rewrite Z.abs_mul. reflexivity. }
    assert (0 <= Z.abs x) by apply Z.abs_nonneg.
    rewrite PreH2 in PreH1.
    rewrite Hzabs in PreH1.
    assert (Z.abs x < i).
    { enough (~ i <= Z.abs x) by lia.
      intro Hge.
      assert (i * i * i <= Z.abs x * Z.abs x * Z.abs x).
      { replace (i * i * i) with (i * (i * i)) by ring.
        replace (Z.abs x * Z.abs x * Z.abs x) with (Z.abs x * (Z.abs x * Z.abs x)) by ring.
        apply Z.mul_le_mono_nonneg; try lia.
        apply Z.mul_le_mono_nonneg; lia. }
      nia. }
    specialize (PreH5 (Z.abs x)).
    assert (((Z.abs x) * (Z.abs x)) * (Z.abs x) <> Zabs a_pre).
    { apply PreH5. lia. }
    nia. }
  unfold problem_77_spec_z.
  entailer!.
  tauto.
Qed.

Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  pre_process.
  change (retval_2 = Z.abs a_pre) in PreH2.
  assert (Hex : exists x : Z, a_pre = x * x * x).
  { destruct (Z_lt_ge_dec a_pre 0) as [Hneg | Hnonneg].
    - exists (- i).
      assert (Z.abs a_pre = - a_pre) by (apply Z.abs_neq; lia).
      nia.
    - exists i.
      assert (Z.abs a_pre = a_pre) by (apply Z.abs_eq; lia).
      nia. }
  unfold problem_77_spec_z.
  entailer!.
  split; intro H.
  - exact Hex.
  - lia.
Qed.

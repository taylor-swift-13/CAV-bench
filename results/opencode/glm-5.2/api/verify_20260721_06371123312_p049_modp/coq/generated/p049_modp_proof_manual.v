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
From SimpleC.EE.CAV.verify_20260721_06371123312_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260721_06371123312_p049_modp Require Import p049_modp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p049_modp.
Local Open Scope sac.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  pre_process.
  Exists 0.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Z.pow_0_r. lia.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  pre_process.
  Exists (Z.quot (out * 2) p_pre + 2 * k_2).
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial.
      apply Z.rem_nonneg; lia.
    + dump_pre_spatial.
      assert (Hb : p_pre <> 0) by lia.
      assert (Hnn : 0 <= Z.rem (out * 2) p_pre) by (apply Z.rem_nonneg; [exact Hb|lia]).
      pose proof (Z.rem_bound_abs (out * 2) p_pre Hb) as Habs.
      rewrite (Z.abs_eq (Z.rem (out * 2) p_pre) Hnn) in Habs.
      rewrite (Z.abs_eq p_pre) in Habs by lia.
      lia.
    + dump_pre_spatial.
      assert (Hpow : 2 ^ (i + 1) = 2 ^ i * 2).
      { rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity. }
      assert (Hrem : out * 2 = p_pre * Z.quot (out * 2) p_pre + Z.rem (out * 2) p_pre) by apply Z.quot_rem'.
      rewrite Hpow, PreH8.
      nia.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_49_spec.
  intros [Hn Hp].
  apply Zmod_unique with (q := k).
  - lia.
  - assert (Hi : i = n_pre) by lia.
    rewrite Hi in PreH8.
    lia.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_49_spec.
    intros [Hn Hp].
    apply Zmod_unique with (q := k).
    + lia.
    + assert (Hi : i = n_pre) by lia.
      rewrite Hi in PreH8.
      lia.
Qed.

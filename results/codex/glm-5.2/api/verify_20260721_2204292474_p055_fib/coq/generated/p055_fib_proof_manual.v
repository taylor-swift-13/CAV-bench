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
From SimpleC.EE.CAV.verify_20260721_2204292474_p055_fib Require Import p055_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p055_fib.
Local Open Scope sac.

Lemma proof_of_p055_fib_safety_wit_5 : p055_fib_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite H4, H5.
    specialize (H8 i (conj H2 H)).
    destruct H8 as [H8lo H8hi].
    lia.
  - dump_pre_spatial.
    rewrite H4, H5.
    specialize (H8 i (conj H2 H)).
    destruct H8 as [H8lo H8hi].
    lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. replace (i + 1 - 2) with (i - 1) by lia. exact H5.
    + dump_pre_spatial. replace (i + 1 - 1) with i by lia.
      rewrite H4, H5.
      assert (Hfib : fib_seq i = fib_seq (i - 2) + fib_seq (i - 1)).
      { unfold fib_seq.
        rewrite <- Nat2Z.inj_add.
        apply f_equal.
        assert (Hnat_i : Z.to_nat i = S (S (Z.to_nat (i - 2)))).
        { replace i with ((i - 2) + 2) by lia.
          rewrite Z2Nat.inj_add by lia.
          simpl. lia. }
        assert (Hnat_i1 : Z.to_nat (i - 1) = S (Z.to_nat (i - 2))).
        { replace (i - 1) with ((i - 2) + 1) by lia.
          rewrite Z2Nat.inj_add by lia.
          simpl. lia. }
        rewrite Hnat_i, Hnat_i1.
        simpl. reflexivity. }
      lia.
    + dump_pre_spatial. rewrite H4, H5.
      specialize (H8 i (conj H2 H)). destruct H8 as [H8lo H8hi]. lia.
    + dump_pre_spatial. rewrite H4, H5.
      specialize (H8 i (conj H2 H)). destruct H8 as [H8lo H8hi]. lia.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_55_spec.
    split.
    + lia.
    + assert (Hi : i = n_pre + 1) by lia.
      rewrite Hi in H5.
      rewrite H5. f_equal. lia.
Qed.

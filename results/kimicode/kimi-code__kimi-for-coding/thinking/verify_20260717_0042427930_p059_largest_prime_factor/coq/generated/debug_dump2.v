Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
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
From SimpleC.EE.CAV.verify_20260717_0042427930_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - match goal with H : lpf_inv _ _ _ |- _ => unfold lpf_inv in H; destruct H as [Hn [Hmod [Hp1 [Hp2 Hq]]]] end.
    assert (Hii : i * i <= n) by admit.
    split_pures.
    + dump_pre_spatial; lia.
    + clear Hp1 Hp2 Hq Hmod Hn. dump_pre_spatial; nia.
    + clear Hp1 Hp2 Hq Hmod. dump_pre_spatial; nia.
    + clear Hp1 Hp2 Hq Hmod. dump_pre_spatial; nia.
    + unfold lpf_while_inv. repeat split.
      * clear Hp1 Hp2 Hq Hmod. dump_pre_spatial. idtac "done".
Abort.

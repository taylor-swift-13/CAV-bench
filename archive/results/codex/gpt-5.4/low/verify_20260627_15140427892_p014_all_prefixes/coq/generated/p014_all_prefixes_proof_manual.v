Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260627_15140427892_p014_all_prefixes Require Import p014_all_prefixes_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.

Local Open Scope Z_scope.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_all_prefixes_safety_wit_3 : all_prefixes_safety_wit_3.
Proof.
  left.
  intros.
  entailer!.
  rewrite PreH4 in PreH1.
  unfold valid_prefixes_14 in PreH5.
  unfold string_lib.string_length in PreH1.
  unfold string_length in PreH5.
  set (len := Zlength str_l) in *.
  lia.
Qed.

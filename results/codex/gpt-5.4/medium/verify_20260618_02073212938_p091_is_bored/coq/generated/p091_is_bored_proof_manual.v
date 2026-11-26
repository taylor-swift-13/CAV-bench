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
From SimpleC.EE.CAV.verify_20260618_02073212938_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p091_is_bored.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> len).
    cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: dump_pre_spatial;
      first
        [ assumption
        | lia
        | reflexivity
        | easy
        | (unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix; reflexivity)
        ].
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_1 : p091_is_bored_entail_wit_2_1.
Proof.
  pre_process.
  match goal with
  | Hsum : sum = bored_sum_prefix i l,
    Hstart : isstart = bored_isstart_prefix i l,
    Hisi : isi = bored_isi_prefix i l |- _ =>
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[sum0 start0] isi0];
      simpl in Hsum, Hstart, Hisi;
      subst sum isstart isi
  end.
  assert (Hcharl : Znth i l 0 = 33).
  {
    rewrite app_Znth1 in H by lia.
    exact H.
  }
  split_pure_spatial.
  - cancel (CharArray.full S_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial; try assumption; lia.
    + dump_pre_spatial.
      unfold bored_sum_prefix.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite <- Hst.
      simpl.
      rewrite Hcharl.
      reflexivity.
    + dump_pre_spatial.
      unfold bored_isstart_prefix.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite <- Hst.
      simpl.
      rewrite Hcharl.
      reflexivity.
    + dump_pre_spatial.
      unfold bored_isi_prefix.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite <- Hst.
      simpl.
      rewrite Hcharl.
      reflexivity.
Qed.

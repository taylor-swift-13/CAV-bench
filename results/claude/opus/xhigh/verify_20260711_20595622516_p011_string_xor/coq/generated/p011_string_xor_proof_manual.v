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
From SimpleC.EE.CAV.verify_20260711_20595622516_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  subst retval_2 retval_3.
  prop_apply (CharArray.full_Zlength retval).
  Intros_p Hlen.
  Right.
  Exists l.
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures;
      dump_pre_spatial;
      solve [ lia | assumption | (intros ? [? ?]; exfalso; lia) ].
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  subst retval_2 retval_3.
  prop_apply (CharArray.full_Zlength retval).
  Intros_p Hlen.
  assert (Hcase : nb < na \/ na = nb) by lia.
  destruct Hcase as [Hlt | Heqab].
  - Left.
    Exists l.
    split_pure_spatial.
    + cancel; entailer!.
    + split_pures;
        dump_pre_spatial;
        solve [ lia | assumption | (intros ? [? ?]; exfalso; lia) ].
  - assert (Hab : nb = na) by lia.
    rewrite Hab in *.
    Right.
    Exists l.
    split_pure_spatial.
    + cancel; entailer!.
    + split_pures;
        dump_pre_spatial;
        solve [ lia | assumption | (intros ? [? ?]; exfalso; lia) ].
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  match goal with H : forall _ : Z, _ -> _ \/ _ |- _ => rename H into Hxor end.
  match goal with H : Znth i _ _ = Znth i _ _ |- _ => rename H into Hbr end.
  Left.
  Exists (replace_Znth i 48 out_l0_2).
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures;
      try (dump_pre_spatial;
           solve [ lia | assumption | (rewrite Zlength_replace_Znth; solve [assumption | lia]) ]).
    dump_pre_spatial.
    intros k [Hk0 Hk1].
    assert (Hc : k < i \/ k = i) by lia.
    destruct Hc as [Hlt | Hki].
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hxor; lia.
    + subst k.
      rewrite app_Znth1 in Hbr by lia.
      rewrite app_Znth1 in Hbr by lia.
      left; split.
      * exact Hbr.
      * rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  match goal with H : forall _ : Z, _ -> _ \/ _ |- _ => rename H into Hxor end.
  match goal with H : Znth i _ _ = Znth i _ _ |- _ => rename H into Hbr end.
  Right.
  Exists (replace_Znth i 48 out_l0_2).
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures;
      try (dump_pre_spatial;
           solve [ lia | assumption | (rewrite Zlength_replace_Znth; solve [assumption | lia]) ]).
    dump_pre_spatial.
    intros k [Hk0 Hk1].
    assert (Hc : k < i \/ k = i) by lia.
    destruct Hc as [Hlt | Hki].
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hxor; lia.
    + subst k.
      rewrite app_Znth1 in Hbr by lia.
      rewrite app_Znth1 in Hbr by lia.
      left; split.
      * exact Hbr.
      * rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  match goal with H : forall _ : Z, _ -> _ \/ _ |- _ => rename H into Hxor end.
  match goal with H : Znth i _ _ <> Znth i _ _ |- _ => rename H into Hbr end.
  Left.
  Exists (replace_Znth i 49 out_l0_2).
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures;
      try (dump_pre_spatial;
           solve [ lia | assumption | (rewrite Zlength_replace_Znth; solve [assumption | lia]) ]).
    dump_pre_spatial.
    intros k [Hk0 Hk1].
    assert (Hc : k < i \/ k = i) by lia.
    destruct Hc as [Hlt | Hki].
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hxor; lia.
    + subst k.
      rewrite app_Znth1 in Hbr by lia.
      rewrite app_Znth1 in Hbr by lia.
      right; split.
      * exact Hbr.
      * rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  match goal with H : forall _ : Z, _ -> _ \/ _ |- _ => rename H into Hxor end.
  match goal with H : Znth i _ _ <> Znth i _ _ |- _ => rename H into Hbr end.
  Right.
  Exists (replace_Znth i 49 out_l0_2).
  split_pure_spatial.
  - cancel; entailer!.
  - split_pures;
      try (dump_pre_spatial;
           solve [ lia | assumption | (rewrite Zlength_replace_Znth; solve [assumption | lia]) ]).
    dump_pre_spatial.
    intros k [Hk0 Hk1].
    assert (Hc : k < i \/ k = i) by lia.
    destruct Hc as [Hlt | Hki].
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hxor; lia.
    + subst k.
      rewrite app_Znth1 in Hbr by lia.
      rewrite app_Znth1 in Hbr by lia.
      right; split.
      * exact Hbr.
      * rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  match goal with H : forall _ : Z, _ -> _ \/ _ |- _ => rename H into Hxor end.
  assert (Hi : i = na) by lia.
  subst i.
  Right.
  Exists (sublist 0 na out_l0) na.
  split_pure_spatial.
  - assert (Hterm : replace_Znth na 0 out_l0 = app (sublist 0 na out_l0) (cons 0 nil)).
    { rewrite <- (sublist_self out_l0 (na + 1)) at 1 by lia.
      rewrite (sublist_split 0 (na + 1) na out_l0) by lia.
      rewrite (sublist_single 0 na out_l0) by lia.
      rewrite replace_Znth_app_r by (rewrite Zlength_sublist0 by lia; lia).
      rewrite Zlength_sublist0 by lia.
      rewrite replace_Znth_nothing by (rewrite Zlength_sublist0 by lia; lia).
      replace (na - na) with 0 by lia.
      reflexivity. }
    rewrite Hterm.
    cancel; entailer!.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k [Hk0 Hk1].
      rewrite Znth_sublist0 by lia.
      destruct (Hxor k (conj Hk0 Hk1)) as [[_ Hv] | [_ Hv]]; rewrite Hv; discriminate.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k [Hk0 Hk1].
      rewrite Znth_sublist0 by lia.
      apply Hxor; lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  match goal with H : forall _ : Z, _ -> _ \/ _ |- _ => rename H into Hxor end.
  assert (Hi : i = nb) by lia.
  subst i.
  Left.
  Exists (sublist 0 nb out_l0) nb.
  split_pure_spatial.
  - assert (Hterm : replace_Znth nb 0 out_l0 = app (sublist 0 nb out_l0) (cons 0 nil)).
    { rewrite <- (sublist_self out_l0 (nb + 1)) at 1 by lia.
      rewrite (sublist_split 0 (nb + 1) nb out_l0) by lia.
      rewrite (sublist_single 0 nb out_l0) by lia.
      rewrite replace_Znth_app_r by (rewrite Zlength_sublist0 by lia; lia).
      rewrite Zlength_sublist0 by lia.
      rewrite replace_Znth_nothing by (rewrite Zlength_sublist0 by lia; lia).
      replace (nb - nb) with 0 by lia.
      reflexivity. }
    rewrite Hterm.
    cancel; entailer!.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k [Hk0 Hk1].
      rewrite Znth_sublist0 by lia.
      destruct (Hxor k (conj Hk0 Hk1)) as [[_ Hv] | [_ Hv]]; rewrite Hv; discriminate.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k [Hk0 Hk1].
      rewrite Znth_sublist0 by lia.
      apply Hxor; lia.
Qed.

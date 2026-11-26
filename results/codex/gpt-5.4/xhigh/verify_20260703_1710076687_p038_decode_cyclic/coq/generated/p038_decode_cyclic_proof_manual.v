Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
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
From SimpleC.EE.CAV.verify_20260703_1710076687_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p038_decode_cyclic.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  pre_process.
  Intros full0.
  split_pures.
  - hnf.
    intros m [m2 [_ [_ _]]].
    subst retval.
    simpl.
    hnf.
    assert (Hcmp : ((len ÷ 3) * 3 ?= INT_MAX)%Z <> Gt).
    { apply (proj2 (Z.compare_le_iff ((len ÷ 3) * 3) INT_MAX)).
      pose proof (Z_mult_quot_le len 3 H3) as [_ Hquot].
      replace ((len ÷ 3) * 3) with (3 * (len ÷ 3)) by lia.
      lia.
    }
    exact Hcmp.
  - hnf.
    intros m [m2 [_ [_ _]]].
    subst retval.
    simpl.
    hnf.
    assert (Hcmp : (INT_MIN ?= (len ÷ 3) * 3)%Z <> Gt).
    { apply (proj2 (Z.compare_le_iff INT_MIN ((len ÷ 3) * 3))).
      pose proof (Z_mult_quot_le len 3 H3) as [Hquot _].
      replace ((len ÷ 3) * 3) with (3 * (len ÷ 3)) by lia.
      lia.
    }
    exact Hcmp.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_1 : p038_decode_cyclic_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  subst retval.
  rewrite CharArray.full_empty.
  entailer!.
  - apply CharArray.undef_full_to_undef_seg.
  - unfold full_decode_len.
    replace (len ÷ 3 * 3) with (3 * (len ÷ 3)) by lia.
    pose proof (Z_mult_quot_le len 3 H3) as [_ Hquot].
    lia.
  - replace (len ÷ 3 * 3) with (3 * (len ÷ 3)) by lia.
    pose proof (Z_mult_quot_le len 3 H3) as [Hquot _].
    lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_2 : p038_decode_cyclic_entail_wit_2.
Proof.
  pre_process.
  Exists prefix_2.
  entailer!.
  assert (Hmod1 : (i + 1) mod 3 = 1).
  {
    rewrite <- (Zrem_Zmod_pos (i + 1) 3) by lia.
    exact H.
  }
  assert (Himod : i mod 3 = 0).
  {
    assert (Hmod : ((i mod 3) + 1) mod 3 = 1).
    {
      rewrite Zplus_mod_idemp_l by lia.
      exact Hmod1.
    }
    assert (Hr : 0 <= i mod 3 < 3) by (apply Z.mod_pos_bound; lia).
    remember (i mod 3) as r eqn:HrEq.
    assert (r = 0 \/ r = 1 \/ r = 2) by lia.
    destruct H16 as [-> | [-> | ->]].
    - reflexivity.
    - simpl in Hmod. discriminate.
    - simpl in Hmod. discriminate.
  }
  apply Z.mod_divide in Himod; [destruct Himod as [t Hi] | lia].
  subst i.
  subst full.
  unfold full_decode_len in *.
  pose proof (Z_mult_quot_le len 3 H2) as [_ Hfull_le].
  lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_3 : p038_decode_cyclic_entail_wit_3.
Proof.
  pre_process.
  Exists prefix_2.
  entailer!.
  assert (Hi_nonzero : i <> 0).
  {
    intro Hi.
    rewrite Hi in H.
    replace ((0 + 1) % 3) with 1 in H by reflexivity.
    apply H.
    reflexivity.
  }
  lia.
Qed.

Lemma proof_of_p038_decode_cyclic_entail_wit_4_1 : p038_decode_cyclic_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_p038_decode_cyclic_entail_wit_4_2 : p038_decode_cyclic_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_p038_decode_cyclic_entail_wit_4_3 : p038_decode_cyclic_entail_wit_4_3.
Proof.
  pre_process.
  Exists (prefix_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (prefix_2 ++ Znth i (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H14.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength prefix_2) with 0 by lia.
        rewrite Znth0_cons.
        unfold decode_char, decode_source_index.
        rewrite Z.ltb_ge by lia.
        rewrite app_Znth1 by lia.
        reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H15.
        lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength prefix_2) with 0 by lia.
        rewrite Znth0_cons.
        rewrite app_Znth1 by lia.
        apply H12.
        lia.
Qed.

Lemma proof_of_p038_decode_cyclic_return_wit_1 : p038_decode_cyclic_return_wit_1.
Proof. Admitted. 

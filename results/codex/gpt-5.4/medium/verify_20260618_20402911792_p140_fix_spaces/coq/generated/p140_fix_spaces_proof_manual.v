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
From SimpleC.EE.CAV.verify_20260618_20402911792_p140_fix_spaces Require Import p140_fix_spaces_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p140_fix_spaces.
Local Open Scope sac.

Lemma proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (retval_2 + 1)).
  rewrite H1.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel.
  - unfold fix_spaces_prefix, fix_spaces_pending, fix_spaces_state.
    simpl.
    split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi_nat : (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in H3. lia. }
  assert (Hc : Znth i l 0 = 32).
  { rewrite app_Znth1 in H by lia. exact H. }
  assert (Hfirstn :
    firstn (Z.to_nat (i + 1)) l =
    firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
  {
    rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1; try exact Hi_nat.
    rewrite firstn_app.
    assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i).
    { rewrite length_firstn. lia. }
    rewrite firstn_all2 by (rewrite Hlen_first; lia).
    rewrite Hlen_first.
    replace (Z.to_nat (i + 1) - Z.to_nat i)%nat with 1%nat by lia.
    simpl.
    unfold Znth.
    reflexivity.
  }
  assert (Hstep :
    fix_spaces_state (i + 1) l =
    scan_step (fix_spaces_state i l) (Znth i l 0)).
  {
    unfold fix_spaces_state.
    rewrite Hfirstn.
    rewrite fold_left_app.
    simpl.
    reflexivity.
  }
  assert (Hprefix : fix_spaces_prefix (i + 1) l = fix_spaces_prefix i l).
  {
    unfold fix_spaces_prefix, fix_spaces_pending in *.
    rewrite Hstep.
    unfold scan_step.
    rewrite Hc.
    rewrite Z.eqb_refl.
    destruct (fix_spaces_state i l) as [out_i pending_i] eqn:Hst.
    simpl in *.
    reflexivity.
  }
  assert (Hpending : fix_spaces_pending (i + 1) l = spacelen + 1).
  {
    unfold fix_spaces_prefix, fix_spaces_pending in *.
    rewrite Hstep.
    unfold scan_step.
    rewrite Hc.
    rewrite Z.eqb_refl.
    destruct (fix_spaces_state i l) as [out_i pending_i] eqn:Hst.
    simpl in *.
    rewrite <- H15.
    lia.
  }
  rewrite Hprefix, Hpending.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out k (fix_spaces_prefix i l)).
    cancel (CharArray.undef_seg out k (len + 1)).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

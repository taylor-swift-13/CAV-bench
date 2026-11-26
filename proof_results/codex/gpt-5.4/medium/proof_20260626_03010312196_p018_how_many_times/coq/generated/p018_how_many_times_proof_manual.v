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
From SimpleC.EE.CAV.proof_20260626_03010312196_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_26 : p018_how_many_times_safety_wit_26.
Proof.
  pre_process.
  subst ok out.
  assert (Hcount_nat_nonneg :
    forall fuel input substring, 0 <= count_matches_upto_nat fuel input substring).
  {
    induction fuel; intros; simpl; try lia.
    specialize (IHfuel input substring).
    destruct (match_at_zb (Z.of_nat fuel) input substring); lia.
  }
  assert (Hcount_nat_le :
    forall fuel input substring,
      count_matches_upto_nat fuel input substring <= Z.of_nat fuel).
  {
    induction fuel; intros; simpl; try lia.
    specialize (IHfuel input substring).
    destruct (match_at_zb (Z.of_nat fuel) input substring); lia.
  }
  split_pures.
  - unfold count_matches_upto.
    pose proof (Hcount_nat_le (Z.to_nat i) l sub) as Hle.
    rewrite Z2Nat.id in Hle by lia.
    dump_pre_spatial.
    lia.
  - unfold count_matches_upto.
    pose proof (Hcount_nat_nonneg (Z.to_nat i) l sub) as Hnonneg.
    dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
    cancel (((&( "n0"))) # Int |-> n).
    cancel (((&( "m0"))) # Int |-> m).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + unfold count_matches_upto.
      dump_pre_spatial.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 : p018_how_many_times_entail_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + exact H0.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + exact H10.
    + exact H11.
    + exact H12.
    + exact H13.
    + exact H14.
    + lia.
    + lia.
    + reflexivity.
    + exact H16.
    + unfold match_progress, match_prefix, mismatch_prefix.
      split.
      * intros _ k Hk.
        lia.
      * intros Hfalse.
        lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + exact H10.
    + exact H11.
    + exact H12.
    + exact H13.
    + exact H14.
    + exact H15.
    + exact H16.
    + exact H17.
    + lia.
    + lia.
    + reflexivity.
    + exact H21.
    + unfold match_progress, match_prefix, mismatch_prefix in *.
      split.
      * intros Hfalse.
        lia.
      * intros _.
        exists j.
        split; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + exact H10.
    + exact H11.
    + exact H12.
    + exact H13.
    + exact H14.
    + exact H15.
    + exact H16.
    + exact H17.
    + lia.
    + lia.
    + reflexivity.
    + exact H21.
    + unfold match_progress, match_prefix, mismatch_prefix in *.
      destruct H22 as [_ Hmismatch].
      split.
      * intros Hfalse.
        lia.
      * intros _.
        destruct (Hmismatch eq_refl) as [k [Hk Hneq]].
        exists k.
        split; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + exact H10.
    + exact H11.
    + exact H12.
    + exact H13.
    + exact H14.
    + exact H15.
    + exact H16.
    + exact H17.
    + lia.
    + lia.
    + exact H20.
    + exact H21.
    + unfold match_progress, match_prefix, mismatch_prefix in *.
      destruct H22 as [_ Hmismatch].
      split.
      * intros Hfalse.
        lia.
      * intros Hok.
        destruct (Hmismatch eq_refl) as [k [Hk Hneq]].
        exists k.
        split; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + exact H10.
    + exact H11.
    + exact H12.
    + exact H13.
    + exact H14.
    + exact H15.
    + exact H16.
    + exact H17.
    + lia.
    + lia.
    + exact H20.
    + exact H21.
    + unfold match_progress, match_prefix, mismatch_prefix in *.
      destruct H22 as [Hmatch _].
      split.
      * intros _ k Hk.
        assert (k < j \/ k = j) by lia.
        destruct H23 as [Hlt | Heq].
        -- apply Hmatch; lia.
        -- subst k.
           exact H.
      * intros Hfalse.
        lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof. Admitted. 

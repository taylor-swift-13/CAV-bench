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
From SimpleC.EE.CAV.verify_20260629_231333v_p087_get_row Require Import p087_get_row_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p087_get_row_safety_wit_4 : p087_get_row_safety_wit_4.
Proof.
  left.
  pre_process.
  Intros.
  assert (Hsum_nonneg :
    forall l : list Z,
      (forall j, 0 <= j < Zlength l -> 0 <= Znth j l 0) ->
      0 <= sum l).
  {
    intros l.
    induction l as [|a l IH]; intros Hall.
    - simpl. lia.
    - simpl.
      assert (Ha : 0 <= a).
      {
        specialize (Hall 0).
        simpl in Hall.
        assert (Hidx : 0 <= 0 < Zlength (a :: l)).
        {
          rewrite Zlength_cons.
          split; [lia |].
          pose proof (Zlength_nonneg l).
          lia.
        }
        specialize (Hall Hidx).
        exact Hall.
      }
      assert (Ht : forall j : Z, 0 <= j < Zlength l -> 0 <= Znth j l 0).
      {
        intros j Hj.
        specialize (Hall (j + 1)).
        assert (Hidx : 0 <= j + 1 < Zlength (a :: l)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg l).
          lia.
        }
        specialize (Hall Hidx).
        simpl in Hall.
        rewrite Znth_cons in Hall by lia.
        replace (j + 1 - 1) with j in Hall by lia.
        exact Hall.
      }
      specialize (IH Ht).
      lia.
  }
  assert (Hsize_nonneg : 0 <= Znth i size_l 0).
  {
    destruct (PreH6 i ltac:(lia)) as [Hlo _].
    exact Hlo.
  }
  assert (Hsuf_nonneg : 0 <= sum (sublist (i + 1) (Zlength size_l) size_l)).
  {
    apply Hsum_nonneg.
    intros j Hj.
    assert (Hj' : 0 <= j < Zlength size_l - (i + 1)).
    {
      rewrite Zlength_sublist in Hj by lia.
      exact Hj.
    }
    rewrite Znth_sublist by lia.
    destruct (PreH6 (i + 1 + j) ltac:(lia)) as [Hlo _].
    replace (j + (i + 1)) with (i + 1 + j) by lia.
    exact Hlo.
  }
  assert (Hdecomp :
    sum size_l =
      total_cells + Znth i size_l 0 +
      sum (sublist (i + 1) (Zlength size_l) size_l)).
  {
    subst total_cells.
    replace (sum size_l) with (sum (sublist 0 (Zlength size_l) size_l)).
    2:{ rewrite (sublist_self size_l (Zlength size_l)) by reflexivity. reflexivity. }
    rewrite (sublist_split 0 (Zlength size_l) (i + 1) size_l) by lia.
    rewrite (sublist_split 0 (i + 1) i size_l) by lia.
    rewrite !sum_app.
    rewrite (sublist_single 0 i size_l) by lia.
    simpl.
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_p087_get_row_safety_wit_9 : p087_get_row_safety_wit_9.
Proof.
  left.
  pre_process.
  prop_apply (store_int_range (&("row_size")) (Znth i size_l 0)).
  Intros.
  change Int.min_signed with INT_MIN in H.
  change Int.max_signed with INT_MAX in H.
  Intros.
  assert (Hsize_nonneg : 0 <= Znth i size_l 0).
  {
    destruct (PreH7 i ltac:(lia)) as [Hlo _].
    exact Hlo.
  }
  assert (Hp_upper : Znth i size_l 0 - 1 <= INT_MAX).
  {
    destruct H as [_ Hmax].
    lia.
  }
  assert (Hp_lower : INT_MIN <= Znth i size_l 0 - 1) by lia.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_1 : p087_get_row_entail_wit_1.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - repeat cancel.
  - exact PreH1.
Qed.

Lemma proof_of_p087_get_row_entail_wit_2 : p087_get_row_entail_wit_2.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_3 : p087_get_row_entail_wit_3.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_4 : p087_get_row_entail_wit_4.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_5 : p087_get_row_entail_wit_5.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_6 : p087_get_row_entail_wit_6.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_7 : p087_get_row_entail_wit_7.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_8 : p087_get_row_entail_wit_8.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_9_1 : p087_get_row_entail_wit_9_1.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_entail_wit_10 : p087_get_row_entail_wit_10.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p087_get_row_return_wit_1 : p087_get_row_return_wit_1.
Proof.
  pre_process.
  entailer!.
Qed.

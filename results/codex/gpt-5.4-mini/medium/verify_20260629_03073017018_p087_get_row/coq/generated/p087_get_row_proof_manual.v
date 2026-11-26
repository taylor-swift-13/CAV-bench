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
From SimpleC.EE.CAV.verify_20260629_03073017018_p087_get_row Require Import p087_get_row_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  left.
  intros x_pre rows_pre row_sizes_pre lst_pre sizes matrix total i
         Hlt Hle0 Hlei Htotal Hprefix Hmatch Hsize_lo Hsize_hi Hsizes.
  prop_apply IntPtrArray2.full_Zlength.
  Intros.
  destruct Hmatch as [_ Hsizes_match].
  set (lens := map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)).
  assert (Hprefix_len : Z.of_nat (length lens) = i).
  {
    subst lens.
    assert (Hmatlen : length matrix = Z.to_nat rows_pre).
    {
      pose proof (Zlength_correct matrix) as Hzc.
      rewrite H in Hzc.
      symmetry in Hzc.
      rewrite <- Hzc.
      rewrite Nat2Z.id.
      reflexivity.
    }
    rewrite length_map.
    rewrite length_firstn.
    rewrite Hmatlen.
    rewrite Nat.min_l by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hfold : fold_left Z.add lens 0 = sum lens).
  {
    subst lens.
    assert (Hfold_aux : forall (l : list Z) (acc : Z),
              fold_left Z.add l acc = acc + sum l).
    {
      intros l.
      induction l as [|a l IH]; intros acc; simpl.
      - lia.
      - rewrite IH.
        lia.
    }
    exact (Hfold_aux (map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)) 0).
  }
  assert (Hlens_bound : forall k : Z, 0 <= k -> 0 <= Znth k lens 0 <= 100).
  {
    intros k Hk.
    unfold lens.
    destruct (Z_lt_ge_dec k (Zlength (map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)))) as [Hltk | Hge].
    - change (0 <= nth (Z.to_nat k) (map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)) 0 <= 100).
      assert (Hklen : (Z.to_nat k < length (map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)))%nat).
      { rewrite Zlength_correct in Hltk. lia. }
      assert (Hklen' : (Z.to_nat k < length (firstn (Z.to_nat i) matrix))%nat).
      {
        pose proof (length_map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)) as Hlenmap.
        rewrite Hlenmap in Hklen.
        exact Hklen.
      }
      assert (Hmap_gen : forall l,
                (Z.to_nat k < length l)%nat ->
                nth (Z.to_nat k) (map (fun row : list Z => Zlength row) l) 0 =
                Zlength (nth (Z.to_nat k) l nil)).
      {
        induction (Z.to_nat k) as [|n IH]; intros l Hl; simpl in *.
        - destruct l as [|r rs]; simpl in *; try lia; reflexivity.
        - destruct l as [|r rs]; simpl in *; try lia; apply IH; lia.
      }
      specialize (Hmap_gen (firstn (Z.to_nat i) matrix) Hklen').
      rewrite Hmap_gen.
      assert (Hklt : (Z.to_nat k < Z.to_nat i)%nat).
      { rewrite length_firstn in Hklen'. lia. }
      pose proof (@nth_firstn (list Z) matrix (Z.to_nat k) (Z.to_nat i) nil Hklt) as Hnthfirstn.
      rewrite Hnthfirstn.
      assert (Hkrows_mat : 0 <= k < Zlength matrix) by lia.
      assert (Hkrows : 0 <= k < rows_pre) by lia.
      change (0 <= Zlength (Znth k matrix nil) <= 100).
      rewrite <- (Hsizes_match k Hkrows_mat).
      apply Hsizes.
      exact Hkrows.
    - cbn.
      assert (Hoverflow : nth (Z.to_nat k) (map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)) 0 = 0).
      {
        apply (@nth_overflow Z (map (fun row : list Z => Zlength row) (firstn (Z.to_nat i) matrix)) (Z.to_nat k) 0).
        rewrite Zlength_correct in Hge.
        lia.
      }
      rewrite Hoverflow.
      split; lia.
  }
  assert (Hsum_bound : 0 <= sum lens <= 100 * Z.of_nat (length lens)).
  {
    apply sum_bound.
    exact Hlens_bound.
  }
  assert (Hlens_nat : Z.of_nat (length lens) = i).
  {
    exact Hprefix_len.
  }
  assert (Htotal_bound : total <= 10100).
  {
    subst total.
    rewrite Hfold.
    destruct Hsum_bound as [Hsum_nonneg Hsum_hi].
    rewrite Hlens_nat in Hsum_hi.
    lia.
  }
  split; lia.
Qed.

Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_205512371_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260617_205512371_p005_intersperse.p005_intersperse_lib.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  replace 1 with (0 + 1) by lia.
  rewrite (sublist_single 0 0 l) by lia.
  simpl intersperse_list.
  rewrite (IntArray.full_unfold out_pre 1 nil (Znth 0 l 0)).
  rewrite IntArray.seg_empty.
  entailer!.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_3 : p005_intersperse_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_4 : p005_intersperse_entail_wit_4.
Proof.
  pre_process.
  assert (Hstep :
    intersperse_list (sublist 0 (i + 1) l) delimeter_pre =
    app (app (intersperse_list (sublist 0 i l) delimeter_pre) (cons delimeter_pre nil))
        (cons (Znth i l 0) nil)).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    assert (Hnonempty : sublist 0 i l <> nil).
    {
      intro Hnil.
      assert (HZsub : Zlength (sublist 0 i l) = 0) by (rewrite Hnil; reflexivity).
      rewrite Zlength_sublist in HZsub by lia.
      lia.
    }
    induction (sublist 0 i l) as [|a xs IH].
    - contradiction.
    - destruct xs as [|b xs].
      + simpl. reflexivity.
      + simpl.
        f_equal.
        f_equal.
        apply IH.
        discriminate.
  }
  split_pure_spatial.
  - rewrite Hstep.
    entailer!.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  assert (Hk : k = 2 * numbers_size_pre - 1) by lia.
  subst k.
  Exists (intersperse_list l delimeter_pre).
  split_pure_spatial.
  - rewrite sublist_self by exact (eq_sym H2).
    rewrite IntArray.undef_seg_empty.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    assert (Hlen :
      forall xs d, xs <> nil ->
        Zlength (intersperse_list xs d) = 2 * Zlength xs - 1).
    {
      intros xs.
      induction xs as [|x xs IH]; intros d Hneq.
      - contradiction.
      - destruct xs as [|y xs].
        + simpl.
          rewrite Zlength_cons.
          rewrite Zlength_nil.
          lia.
        + simpl.
          specialize (IH d ltac:(discriminate)).
          change
            (Zlength (x :: d :: intersperse_list (y :: xs) d) =
             2 * Zlength (x :: y :: xs) - 1).
          repeat rewrite Zlength_cons.
          rewrite IH.
          rewrite Zlength_cons.
          lia.
    }
    rewrite <- H2.
    apply Hlen.
    intro Hnil.
    rewrite Hnil in H2.
    rewrite Zlength_nil in H2.
    lia.
Qed.

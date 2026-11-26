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
From SimpleC.EE.CAV.verify_20260622_13263618473_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Local Open Scope sac.

Lemma intersperse_list_snoc_step_manual : forall (l : list Z) (d x : Z),
  l <> [] ->
  intersperse_list (l ++ [x]) d = intersperse_list l d ++ [d] ++ [x].
Proof.
  induction l as [|a l IH]; intros d x Hnil.
  - exfalso; apply Hnil; reflexivity.
  - destruct l as [|b l].
    + simpl. reflexivity.
    + simpl. 
      have H := IH (b :: l) d x.
      { apply H. intro. discriminate. }
      simpl in H.
      rewrite H. reflexivity.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  Exists [Znth 0 l 0].
  entailer!.
  - reflexivity.
  - rewrite intersperse_list_singleton. reflexivity.
  - sep_apply_at_l (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
    cancel.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  Exists (outl_prefix_2 ++ [delimeter_pre] ++ [Znth i l 0]).
  entailer!.
  - rewrite Zlength_app. simpl.
    rewrite Zlength_cons, Zlength_nil.
    simpl.
    rewrite H5. rewrite H3.
    lia.
  - rewrite app_assoc.
    rewrite <- H6.
    rewrite (sublist_split 0 (i+1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite intersperse_list_snoc_step_manual.
    + reflexivity.
    + apply Zlength_sublist in H4 as Hlen.
      2: { rewrite H2. split; lia. }
      rewrite Hlen. lia.
  - cancel.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  Exists outl_prefix.
  entailer!.
  - assert (i = numbers_size_pre) by lia. subst i.
    rewrite H3. lia.
  - assert (i = numbers_size_pre) by lia. subst i.
    rewrite H3.
    sep_apply_at_l (IntArray.seg_to_full out_pre 0 (2 * numbers_size_pre - 1) outl_prefix).
    cancel.
Qed.


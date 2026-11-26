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
From SimpleC.EE.CAV.verify_20260610_030418v_p126_is_sorted Require Import p126_is_sorted_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p126_is_sorted.
Local Open Scope sac.

Lemma proof_of_p126_is_sorted_entail_wit_1 : p126_is_sorted_entail_wit_1.
Proof.
  unfold p126_is_sorted_entail_wit_1.
  unfold derivable1, andp, coq_prop.
  intros lst_size_pre lst_pre input_l m H.
  simpl in H |- *.
  destruct H as [[[[H0 Hmax] Hlen] Hpre] Hfull].
  assert (Hok: problem_126_ok (Positional.sublist 0 1 input_l)).
  {
    destruct input_l as [|a tl].
    - unfold problem_126_ok, sorted_nondecreasing, appears_at_most_twice; simpl; split.
      + intros j Hj. exfalso. lia.
      + intros x. simpl. lia.
    - unfold problem_126_ok, sorted_nondecreasing, appears_at_most_twice; simpl; split.
      + intros j Hj. exfalso. lia.
      + intros x. simpl. destruct (Z.eq_dec a x); lia.
  }
  repeat match goal with
  | |- _ /\ _ => split
  | |- problem_126_ok _ => exact Hok
  | |- IntArray.full _ _ _ _ => exact Hfull
  | |- _ => try assumption; try lia
  end.
Qed.

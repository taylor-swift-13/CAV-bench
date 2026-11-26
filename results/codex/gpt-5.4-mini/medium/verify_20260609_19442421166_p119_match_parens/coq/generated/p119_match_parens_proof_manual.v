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
From SimpleC.EE.CAV.verify_20260609_19442421166_p119_match_parens Require Import p119_match_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p119_match_parens.
Local Open Scope sac.

Lemma proof_of_p119_match_parens_safety_wit_5 : p119_match_parens_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat i) l1).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_8 : p119_match_parens_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat i) l1).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_24 : p119_match_parens_safety_wit_24.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat (len1 + i)) (app l1 l2)).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_27 : p119_match_parens_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat (len1 + i)) (app l1 l2)).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_49 : p119_match_parens_safety_wit_49.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat i) l2).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_52 : p119_match_parens_safety_wit_52.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat i) l2).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_68 : p119_match_parens_safety_wit_68.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat (len2 + i)) (app l2 l1)).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

Lemma proof_of_p119_match_parens_safety_wit_71 : p119_match_parens_safety_wit_71.
Proof.
  pre_process.
  split_pures.
  repeat match goal with H : count = _ |- _ => rewrite H in *; clear H end.
  assert (Hdelta : forall x, -1 <= paren_delta x <= 1).
  { intro x; unfold paren_delta.
    destruct (Z.eqb x 40) eqn:H40;
    destruct (Z.eqb x 41) eqn:H41; lia.
  }
  assert (Habs : forall n l, - Z.of_nat n <= paren_level_upto_nat n l <= Z.of_nat n).
  { induction n as [|n IH]; intro l; simpl.
    - lia.
    - specialize (IH l). destruct IH as [IHl IHr].
      specialize (Hdelta (Znth (Z.of_nat n) l 0)).
      lia.
  }
  unfold paren_level_upto in *.
  specialize (Habs (Z.to_nat (len2 + i)) (app l2 l1)).
  rewrite Z2Nat.id in Habs by lia.
  lia.
Qed.

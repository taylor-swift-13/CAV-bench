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
From SimpleC.EE.CAV.verify_20260615_19430014551_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Proof.
  pre_process.
  match goal with
  | Hcount : count = count_regular_vowels_upto i l,
    Hlen : Zlength l = len,
    Hile : i <= len,
    Hi0 : 0 <= i |- _ =>
      assert (0 <= count_regular_vowels_upto i l <= i) as Hbound
  end.
  {
    unfold count_regular_vowels_upto.
    assert ((Z.to_nat i <= length l)%nat) as Hnat.
    {
      assert (length l = Z.to_nat len) as Hlen_nat.
      {
        rewrite Zlength_correct in H12.
        lia.
      }
      rewrite Hlen_nat.
      lia.
    }
    assert (0 <= count_regular_vowels_list (firstn (Z.to_nat i) l) <=
            Z.of_nat (length (firstn (Z.to_nat i) l))) as Hpref_bound.
    {
      generalize (firstn (Z.to_nat i) l).
      intro pref.
      induction pref as [|x xs IH].
      - simpl. lia.
      - simpl.
        destruct IH as [IHlo IHhi].
        replace (Z.pos (Pos.of_succ_nat (length xs))) with (Z.of_nat (length xs) + 1) by lia.
        destruct (is_regular_vowel x); simpl.
        + destruct (count_regular_vowels_list xs) eqn:Hcnt; simpl in *; nia.
        + nia.
    }
    assert (Z.of_nat (length (firstn (Z.to_nat i) l)) = i) as Hpref_len.
    {
      rewrite firstn_length.
      rewrite Nat.min_l by exact Hnat.
      lia.
    }
    rewrite Hpref_len in Hpref_bound.
    exact Hpref_bound.
  }
  destruct Hbound as [Hbound_lo Hbound_hi].
  rewrite H17 in Hbound_lo, Hbound_hi.
  lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Proof. apply proof_of_p064_vowels_count_safety_wit_13. Qed.

Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2 : p064_vowels_count_entail_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_1 : p064_vowels_count_entail_wit_3_1.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_2 : p064_vowels_count_entail_wit_3_2.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_3 : p064_vowels_count_entail_wit_3_3.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_4 : p064_vowels_count_entail_wit_3_4.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_5 : p064_vowels_count_entail_wit_3_5.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_6 : p064_vowels_count_entail_wit_3_6.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_7 : p064_vowels_count_entail_wit_3_7.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_8 : p064_vowels_count_entail_wit_3_8.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_9 : p064_vowels_count_entail_wit_3_9.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_10 : p064_vowels_count_entail_wit_3_10.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_3_11 : p064_vowels_count_entail_wit_3_11.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof. pre_process. Qed.

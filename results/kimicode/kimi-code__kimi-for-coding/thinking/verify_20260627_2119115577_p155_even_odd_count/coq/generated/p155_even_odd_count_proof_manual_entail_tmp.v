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
From SimpleC.EE.CAV.verify_20260627_2119115577_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  unfold digit_count_state, count_result_c, c_digits.
  repeat split; try lia.
  exists (Z.to_nat (Zabs num_pre) + 1)%nat.
  split; [lia|].
  split.
  - rewrite H0. destruct (Z.abs num_pre =? 0) eqn:Hneq; [lia | reflexivity].
  - assert (Hlen: forall fuel w, 0 <= w -> Zlength (c_digits_fuel fuel w) <= Z.of_nat fuel).
    { induction fuel as [|fuel' IH]; intros; simpl.
      - rewrite Zlength_nil. lia.
      - destruct (Z.abs w =? 0) eqn:Hw0.
        + rewrite Zlength_nil. lia.
        + set (h := Z.abs w % 10) in *.
          set (t := c_digits_fuel fuel' (Z.abs w ÷ 10)) in *.
          apply Z.le_trans with (Zlength t + 1).
          * assert (EQ: Zlength (h :: t) = Zlength t + 1).
            { rewrite Zlength_cons. unfold Z.succ. lia. }
            lia.
          * apply Z.le_trans with (Z.of_nat fuel' + 1).
            -- assert (Hquot: 0 <= Z.abs w ÷ 10).
               { apply Z.quot_pos; lia. }
               apply IH in Hquot.
               lia.
            -- pose proof (Nat2Z.inj_succ fuel') as HS.
               rewrite HS.
               lia. } }
    rewrite H0. apply Hlen. unfold Zabs. apply Z.abs_nonneg.
Qed.

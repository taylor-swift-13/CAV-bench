Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260622_01120418307_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  all: unfold pal_reverse_loop_state in H0.
  all: destruct H0 as [Hx [fuel [Ht [Hfuel Hrest]]]].
  all: destruct Hfuel as
         [ [Hfuel_eq Hr_bound]
         | [ [Hfuel_eq Hr_bound]
           | [ [Hfuel_eq Hr_bound]
             | [ [Hfuel_eq Hr_bound]
               | [Hfuel_eq Hr_bound] ] ] ] ].
  all: clear Hrest.
  all: subst fuel.
  all: assert (Hmod_bound: 0 <= t0 % 10 < 10)
         by (rewrite Z.rem_mod by lia;
             rewrite Z.sgn_pos by lia;
             rewrite Z.abs_eq by lia;
             rewrite Z.abs_eq by lia;
             rewrite Z.mul_1_l;
             apply Z.mod_pos_bound; lia).
  all: assert (Hmod_disj:
           t0 % 10 = 0 \/ t0 % 10 = 1 \/ t0 % 10 = 2 \/ t0 % 10 = 3 \/ t0 % 10 = 4 \/
           t0 % 10 = 5 \/ t0 % 10 = 6 \/ t0 % 10 = 7 \/ t0 % 10 = 8 \/ t0 % 10 = 9)
         by (assert (Hrange: forall x : Z,
                        0 <= x < 10 ->
                        x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/
                        x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/ x = 9) by lia;
             apply Hrange; exact Hmod_bound).
  all: destruct Hmod_disj as
         [Heq | [Heq | [Heq | [Heq | [Heq | [Heq | [Heq | [Heq | [Heq | Heq] ] ] ] ] ] ] ] ];
    rewrite Heq; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state.
      repeat split; try lia.
      exists 4%nat.
      repeat split; try lia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  all: unfold pal_reverse_loop_state in H0.
  all: destruct H0 as [Hx [fuel [Ht [Hfuel Hrest]]]].
  all: destruct Hfuel as
         [ [Hfuel_eq Hr_bound]
         | [ [Hfuel_eq Hr_bound]
           | [ [Hfuel_eq Hr_bound]
             | [ [Hfuel_eq Hr_bound]
               | [Hfuel_eq Hr_bound] ] ] ] ].
  all: clear Hrest.
  all: subst fuel.
  all: lia.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    apply pal_reverse_loop_state_step; [exact H | exact H0].
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state in H1.
      destruct H1 as [Hx [fuel [Ht [Hfuel Hrest]]]].
      destruct Hrest as [Hbound Heq].
      destruct Hfuel as
        [ [Hfuel_eq Hr_bound]
        | [ [Hfuel_eq Hr_bound]
          | [ [Hfuel_eq Hr_bound]
            | [ [Hfuel_eq Hr_bound]
              | [Hfuel_eq Hr_bound] ] ] ] ].
      all: rewrite Hfuel_eq in Hbound, Heq; subst fuel.
      all: assert (Ht0: t0 = 0) by lia; subst t0.
      all: simpl in Heq.
      all: rewrite H in Heq.
      all: unfold is_pal_model, is_palindrome.
      all: assert (Hle: x_pre <=? 0 = false) by (apply Z.leb_gt; lia).
      all: rewrite Hle.
      all: assert (Heqb: reverse_digits_loop 4 x_pre 0 =? x_pre = true) by (apply Z.eqb_eq; symmetry; exact Heq).
      all: rewrite Heqb.
      all: reflexivity.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state in H1.
      destruct H1 as [Hx [fuel [Ht [Hfuel Hrest]]]].
      destruct Hrest as [Hbound Heq].
      destruct Hfuel as
        [ [Hfuel_eq Hr_bound]
        | [ [Hfuel_eq Hr_bound]
          | [ [Hfuel_eq Hr_bound]
            | [ [Hfuel_eq Hr_bound]
              | [Hfuel_eq Hr_bound] ] ] ] ].
      all: rewrite Hfuel_eq in Hbound, Heq; subst fuel.
      all: assert (Ht0: t0 = 0) by lia; subst t0.
      all: simpl in Heq.
      all: assert (Hneq: reverse_digits_loop 4 x_pre 0 <> x_pre)
            by (intro Hc; pose proof (eq_trans Heq Hc) as Hc'; apply H; exact Hc').
      all: unfold is_pal_model, is_palindrome.
      all: replace (x_pre <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      all: assert (Heqb: reverse_digits_loop 4 x_pre 0 =? x_pre = false) by (apply Z.eqb_neq; exact Hneq).
      all: rewrite Heqb.
      all: reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_7 : p107_even_odd_palindrome_safety_wit_7.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_23 : p107_even_odd_palindrome_safety_wit_23.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_25 : p107_even_odd_palindrome_safety_wit_25.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_26 : p107_even_odd_palindrome_safety_wit_26.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_27 : p107_even_odd_palindrome_safety_wit_27.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_28 : p107_even_odd_palindrome_safety_wit_28.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_2_pure : p107_even_odd_palindrome_partial_solve_wit_2_pure.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_3_pure : p107_even_odd_palindrome_partial_solve_wit_3_pure.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_4_pure : p107_even_odd_palindrome_partial_solve_wit_4_pure.
Proof. Admitted.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_5_pure : p107_even_odd_palindrome_partial_solve_wit_5_pure.
Proof. Admitted.

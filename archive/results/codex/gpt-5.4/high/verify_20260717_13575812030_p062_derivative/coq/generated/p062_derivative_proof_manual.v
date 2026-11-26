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
From SimpleC.EE.CAV.verify_20260717_13575812030_p062_derivative Require Import p062_derivative_goal.
From SimpleC.EE.CAV.verify_20260717_13575812030_p062_derivative Require Import p062_derivative_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p062_derivative.
Local Open Scope sac.

Lemma proof_of_derivative_safety_wit_4_split_goal_1 : derivative_safety_wit_4_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_62_pre_z in PreH5.
  destruct PreH5 as [_ Hbound].
  specialize (Hbound i).
  lia.
Qed.

Lemma proof_of_derivative_safety_wit_4_split_goal_2 : derivative_safety_wit_4_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_62_pre_z in PreH5.
  destruct PreH5 as [_ Hbound].
  specialize (Hbound i).
  lia.
Qed.

Lemma proof_of_derivative_safety_wit_4 : derivative_safety_wit_4.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_62_pre_z in PreH5.
    destruct PreH5 as [_ Hbound].
    specialize (Hbound i).
    lia.
  - dump_pre_spatial.
    unfold problem_62_pre_z in PreH5.
    destruct PreH5 as [_ Hbound].
    specialize (Hbound i).
    lia.
Qed.

Lemma proof_of_derivative_entail_wit_1 : derivative_entail_wit_1.
Proof.
  right.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre (xs_size_pre - 1)).
  Exists (@nil Z).
  change (1 - 1) with 0.
  rewrite (IntArray.seg_empty out_pre 0 0).
  entailer!.
Qed.

Lemma proof_of_derivative_entail_wit_2 : derivative_entail_wit_2.
Proof.
  right.
  pre_process.
  Exists (app prefix_2 (cons (i * Znth i input 0) nil)).
  replace ((i - 1) + 1) with i by lia.
  replace ((i + 1) - 1) with i by lia.
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 i (app prefix_2 (cons (i * Znth i input 0) nil))).
  - split_pures.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app, PreH8, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      destruct input as [| x tl].
      {
        unfold problem_62_pre_z in PreH5.
        destruct PreH5 as [Hneq _].
        contradiction.
      }
      unfold problem_62_prefix_z in *.
      rewrite PreH9.
      unfold Znth at 1.
      replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia.
      simpl.
      assert (Hstep :
        forall (k : Z) (xs : list Z) (m : nat),
          (m < length xs)%nat ->
          derivative_from_62 k (firstn m xs) ++
          ((k + Z.of_nat m) * nth m xs 0) :: nil =
          derivative_from_62 k (firstn (S m) xs)).
      {
        intros k xs.
        revert k.
        induction xs as [| a xs IH]; intros k m Hlt.
        - inversion Hlt.
        - destruct m as [| m].
          + simpl.
            rewrite Z.add_0_r.
            reflexivity.
	          + simpl in *.
	            simpl.
	            f_equal.
	            replace (k + Z.pos (Pos.of_succ_nat m)) with ((k + 1) + Z.of_nat m) by lia.
	            apply (IH (k + 1) m).
	            lia.
      }
      assert (Hlt_tl : (Z.to_nat (i - 1) < length tl)%nat).
      {
        assert (Hi_tl : i - 1 < Zlength tl) by (rewrite Zlength_cons in PreH4; lia).
        pose proof (Zlength_correct tl) as Hlen_tl.
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Hlen_tl.
        lia.
      }
      replace i with (1 + Z.of_nat (Z.to_nat (i - 1))) by (rewrite Z2Nat.id by lia; lia).
      replace (Z.to_nat (1 + Z.of_nat (Z.to_nat (i - 1)) - 1))
        with (Z.to_nat (i - 1)) by (rewrite Z2Nat.id by lia; lia).
      replace (Z.to_nat (1 + Z.of_nat (Z.to_nat (i - 1)) + 1 - 1))
        with (S (Z.to_nat (i - 1))) by lia.
      change (Znth (i - 1) tl 0) with (nth (Z.to_nat (i - 1)) tl 0).
      exact (Hstep 1 tl (Z.to_nat (i - 1)) Hlt_tl).
Qed.

Lemma proof_of_derivative_return_wit_1_split_goal_1 : derivative_return_wit_1_split_goal_1.
Proof.
  intros xs_size_pre input prefix i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  assert (Hi : i = xs_size_pre) by lia.
  subst i.
  unfold problem_62_spec_z, derivative_62.
  unfold problem_62_prefix_z in PreH9.
  rewrite PreH9.
  destruct input as [| x tl].
  - unfold problem_62_pre_z in PreH5.
    destruct PreH5 as [Hneq _].
    contradiction.
	  - rewrite firstn_all2.
	    + reflexivity.
	    + pose proof (Zlength_correct tl) as Hlen_tl.
	      rewrite Zlength_cons in PreH4.
	      assert (Hlen_tl_nat : length tl = Z.to_nat (xs_size_pre - 1)).
	      {
	        assert (HeqZ : xs_size_pre - 1 = Zlength tl) by lia.
	        rewrite HeqZ.
	        rewrite Zlength_correct.
	        rewrite Nat2Z.id.
	        reflexivity.
	      }
	      simpl.
	      rewrite Hlen_tl_nat.
	      lia.
Qed.

Lemma proof_of_derivative_return_wit_1_split_goal_2 : derivative_return_wit_1_split_goal_2.
Proof.
  intros xs_size_pre input prefix i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  assert (Hi : i = xs_size_pre) by lia.
  lia.
Qed.

Lemma proof_of_derivative_return_wit_1 : derivative_return_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      eapply proof_of_derivative_return_wit_1_split_goal_1; eauto.
    + dump_pre_spatial.
      eapply proof_of_derivative_return_wit_1_split_goal_2; eauto.
Qed.

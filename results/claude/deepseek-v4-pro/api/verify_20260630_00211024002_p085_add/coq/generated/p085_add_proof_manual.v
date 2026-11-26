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
From SimpleC.EE.CAV.verify_20260630_00211024002_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  unfold add_int_range in H6.
  specialize (H6 i H1).
  rewrite H3 in H0.
  rewrite (Z.mul_comm i 2) in H0.
  specialize (H6 H0).
  destruct H6 as [_ Hrange].
  destruct Hrange as [Hlo Hhi].
  rewrite <- (Z.mul_comm i 2) in Hlo.
  rewrite <- (Z.mul_comm i 2) in Hhi.
  split_pures.
  - dump_pre_spatial. rewrite H2. exact Hhi.
  - dump_pre_spatial. rewrite H2. exact Hlo.
Qed.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H2.
      unfold sum_even_at_odd_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))%nat by lia.
      unfold sum_even_at_odd_upto_nat. fold sum_even_at_odd_upto_nat.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite <- (Z.mul_comm i 2).
      rewrite H. simpl. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H2.
      unfold sum_even_at_odd_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i))%nat by lia.
      unfold sum_even_at_odd_upto_nat. fold sum_even_at_odd_upto_nat.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite <- (Z.mul_comm i 2).
      apply Z.eqb_neq in H. rewrite H. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma sum_even_at_odd_upto_nat_stable: forall (n m : nat) (l : list Z),
  (n <= m)%nat ->
  (forall j, (n <= j < m)%nat -> Z.of_nat j * 2 + 1 >= Zlength l) ->
  sum_even_at_odd_upto_nat m l = sum_even_at_odd_upto_nat n l.
Proof.
  induction 1 as [|m Hle IH]; [reflexivity|].
  intros Hout.
  assert (Hm: Z.of_nat m * 2 + 1 >= Zlength l).
  { apply Hout; lia. }
  simpl (sum_even_at_odd_upto_nat (S m) l).
  unfold Znth.
  assert (Hlen: (length l <= Z.to_nat (2 * Z.of_nat m + 1))%nat).
  { rewrite Zlength_correct in Hm. lia. }
  rewrite nth_overflow by exact Hlen.
  simpl.
  rewrite Z.add_0_r.
  apply IH.
  intros j Hj. apply Hout. lia.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  (* pre_process consumed i*2 <= lst_size_pre, but we can assert it from
     the fact that it's part of the loop invariant which pre_process proved.
     Actually, the goal after pre_process is already simplified. Let's just
     prove it using the stability lemma. *)
  unfold problem_85_spec.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial.
      rewrite H1. rewrite <- H2.
      unfold sum_even_at_odd_upto.
      (* Goal: sum_even_at_odd_upto_nat (Z.to_nat i) lv =
               sum_even_at_odd_upto_nat (Z.to_nat (lst_size_pre / 2)) lv *)
      (* From H: i*2+1 >= lst_size_pre, we know i >= (lst_size_pre-1)/2.
         Since lst_size_pre/2 <= i (proved below), the extra iterations
         access out-of-bounds and don't change the sum. *)
      apply sum_even_at_odd_upto_nat_stable
        with (n := Z.to_nat (lst_size_pre / 2)) (m := Z.to_nat i) (l := lv).
      -- (* n <= m *)
        apply Z2Nat.inj_le; [apply Z.div_pos; lia|lia|].
        (* Need: lst_size_pre/2 <= i *)
        cut (lst_size_pre < 2 * (i + 1)). { intros H'; apply Z.div_lt_upper_bound in H'; lia. }
        lia.
      -- intros j [Hle Hlt].
        apply Nat2Z.inj_lt in Hlt.
        apply Nat2Z.inj_le in Hle.
        rewrite <- H2.
        assert (Heq1: Z.of_nat (Z.to_nat (lst_size_pre / 2)) = lst_size_pre / 2).
        { apply Z2Nat.inj.
          - apply Nat2Z.is_nonneg.
          - apply Z.div_pos; [lia|lia].
          - reflexivity. }
        assert (Heq2: Z.of_nat (Z.to_nat i) = i).
        { apply Z2Nat.inj.
          - apply Nat2Z.is_nonneg.
          - lia.
          - reflexivity. }
        rewrite Heq1 in Hle. rewrite Heq2 in Hlt. lia.
    + dump_pre_spatial. assumption.
Qed.



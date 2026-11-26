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
From SimpleC.EE.CAV.verify_20260722_12400426794_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260722_12400426794_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p077_iscuber.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_iscuber_entail_wit_2_split_goal_1 : iscuber_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_iscuber_entail_wit_2_split_goal_2 : iscuber_entail_wit_2_split_goal_2.
Proof. Abort.

(* Loop invariant preservation.
   Context (after pre_process): i*i*i <> retval_2, retval_2 = Zabs a_pre,
   i*i*i <= retval, retval = Zabs a_pre, a_pre bounds, 0 <= i, i <= 1290,
   and forall j in [0,i), j^3 <> Zabs a_pre.
   Goal: invariant holds at i+1, i.e. a_pre bounds, 0 <= i+1, i+1 <= 1290,
   and forall j in [0,i+1), j^3 <> Zabs a_pre.
   - i+1 <= 1290: i^3 < Zabs a_pre <= 2146689000 = 1290^3, with 0 <= i, so i < 1290.
   - forall j < i+1: j < i uses the invariant; j = i uses i^3 <> Zabs a_pre. *)
Lemma proof_of_iscuber_entail_wit_2 : iscuber_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hlt : i * i * i < Zabs a_pre) by lia.
      assert (Habs : Zabs a_pre <= 2146689000) by lia.
      assert (Hc : i * i * i < 2146689000) by lia.
      nia.
    + dump_pre_spatial.
      intros j [Hj1 Hj2].
      destruct (Z_lt_le_dec j i) as [Hji | Hji].
      * apply PreH9. split; [exact Hj1 | exact Hji].
      * assert (Hjeq : j = i) by lia. subst j. lia.
Qed.

Lemma proof_of_iscuber_return_wit_1_split_goal_1 : iscuber_return_wit_1_split_goal_1.
Proof. Abort.

(* Exit path: loop condition false, so i^3 > Zabs a_pre, and return 0.
   Goal: problem_77_spec_z a_pre 0, i.e. ~(exists x, a_pre = x^3).
   Suppose a_pre = x^3. Then Zabs a_pre = (Zabs x)^3 (y^3 with y >= 0).
   From i^3 > Zabs a_pre = y^3 and 0 <= i, strict cube monotonicity gives i > y,
   so 0 <= y < i, and the invariant instantiated at j = y yields y^3 <> Zabs a_pre,
   contradicting Zabs a_pre = y^3. *)
Lemma proof_of_iscuber_return_wit_1 : iscuber_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_77_spec_z.
    split.
    + intros H. exfalso. apply H. reflexivity.
    + intros [x Hx]. exfalso.
      assert (HAbs : Zabs a_pre = Zabs x * Zabs x * Zabs x).
      { subst a_pre. rewrite Z.abs_mul, Z.abs_mul. reflexivity. }
      set (y := Zabs x) in *.
      assert (Hy : 0 <= y) by lia.
      assert (Hgt : i * i * i > y * y * y).
      { rewrite <- HAbs. lia. }
      assert (Hmono : forall u v, 0 <= u -> 0 <= v -> u * u * u > v * v * v -> u > v).
      { intros u v Hu Hv Hg.
        assert (u <= v -> u * u * u <= v * v * v) by
          (intro; assert (Hs : 0 <= v * v + v * u + u * u) by nia;
                 assert (Hd : 0 <= v - u) by lia; nia).
        lia. }
      assert (Hi_gt_y : i > y) by (apply Hmono; [exact PreH5 | exact Hy | exact Hgt]).
      assert (Hne : y * y * y <> Zabs a_pre).
      { apply (PreH7 y). split; [exact Hy | lia]. }
      lia.
Qed.

Lemma proof_of_iscuber_return_wit_2_split_goal_1 : iscuber_return_wit_2_split_goal_1.
Proof. Abort.

(* Found path: i^3 = Zabs a_pre with 0 <= i, return 1.
   Goal: problem_77_spec_z a_pre 1, i.e. exists x, a_pre = x^3.
   - a_pre >= 0: Zabs a_pre = a_pre, so a_pre = i^3, witness x = i.
   - a_pre <  0: Zabs a_pre = -a_pre, so a_pre = -(i^3) = (-i)^3, witness x = -i. *)
Lemma proof_of_iscuber_return_wit_2 : iscuber_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_77_spec_z.
    split.
    + intros _.
      destruct (Z_lt_le_dec 0 a_pre) as [Hpos | Hneg].
      * exists i. lia.
      * exists (-i). assert (Ha : a_pre = - (i * i * i)) by lia. subst a_pre. ring.
    + intros _. lia.
Qed.

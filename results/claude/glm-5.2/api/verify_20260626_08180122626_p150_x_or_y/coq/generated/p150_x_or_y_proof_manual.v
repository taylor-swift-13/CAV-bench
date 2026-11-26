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
From SimpleC.EE.CAV.verify_20260626_08180122626_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import Coq.ZArith.Znumtheory.
Require Import p150_x_or_y.
Local Open Scope sac.

Ltac drop := dump_pre_spatial.
Ltac setup_div :=
  match goal with
  | [ Hq : context[?x <= ?n ÷ ?x] |- _ ] =>
      let Hne := fresh "Hne" in
      let Hnpos := fresh "Hnpos" in
      let Hqr := fresh "Hqr" in
      let Hrem := fresh "Hrem" in
      assert (Hne : (x <> 0)%Z) by lia;
      assert (Hnpos : (0 <= n)%Z) by lia;
      pose proof (Z.quot_rem n x Hne) as Hqr;
      pose proof (Z.rem_nonneg n x Hne Hnpos) as Hrem
  end.

Ltac prove_i_lt_n := setup_div; nia.

(* ===== safety_wit_13 ===== *)
Lemma proof_of_p150_x_or_y_safety_wit_13 : p150_x_or_y_safety_wit_13.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. split_pures.
  - drop. prove_i_lt_n.
  - drop. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_14 : p150_x_or_y_safety_wit_14.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. split_pures.
  - drop. prove_i_lt_n.
  - drop. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_15 : p150_x_or_y_safety_wit_15.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. split_pures.
  - drop. prove_i_lt_n.
  - drop. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_16 : p150_x_or_y_safety_wit_16.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. split_pures.
  - drop. prove_i_lt_n.
  - drop. lia.
Qed.

(* ===== entail_wit_1 : invariant init ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  intros y_pre x_pre n_pre d_2. pre_process. Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H0.
    + drop. exact H1.
    + drop. exact H2.
    + drop. exact H3.
    + drop. exact H4.
    + drop. exact H5.
    + drop. lia.
    + drop. lia.
    + drop. assert (Hne : (2 <> 0)%Z) by lia; apply Z.quot_pos; lia.
    + drop. assert (Hq : (n_pre ÷ 2 <= n_pre)%Z) by (apply Z.quot_le_upper_bound; lia); lia.
    + drop. reflexivity.
    + drop. intros _ d [Ha Hb]. exfalso. lia.
    + drop. intros Hd. discriminate.
Qed.

(* ===== entail_wit_2_1 : isp=1, n%i==0 -> isp:=0 ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H1.
    + drop. exact H2.
    + drop. exact H3.
    + drop. exact H4.
    + drop. exact H5.
    + drop. exact H6.
    + drop. lia.
    + drop. prove_i_lt_n.
    + drop. assert (Hne : (i + 1 <> 0)%Z) by lia; apply Z.quot_pos; lia.
    + drop. assert (Hq : (n_pre ÷ (i+1) <= n_pre)%Z) by (apply Z.quot_le_upper_bound; lia); lia.
    + drop. reflexivity.
    + drop. intros Hd. discriminate.
    + drop. intros _. exists i. repeat split.
      * lia.
      * prove_i_lt_n.
      * lia.
      * exact H.
Qed.

(* ===== entail_wit_2_2 : isp=0, n%i==0 -> isp:=0 ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H1.
    + drop. exact H2.
    + drop. exact H3.
    + drop. exact H4.
    + drop. exact H5.
    + drop. exact H6.
    + drop. lia.
    + drop. prove_i_lt_n.
    + drop. assert (Hne : (i + 1 <> 0)%Z) by lia; apply Z.quot_pos; lia.
    + drop. assert (Hq : (n_pre ÷ (i+1) <= n_pre)%Z) by (apply Z.quot_le_upper_bound; lia); lia.
    + drop. reflexivity.
    + drop. intros Hd. discriminate.
    + drop. intros _.
      pose proof (H13 H11) as [d3 [[[Ha1 Ha2] Ha3] Hc]].
      exists d3. repeat split; [exact Ha1 | exact Ha2 | lia | exact Hc].
Qed.

(* ===== entail_wit_2_3 : isp=0, n%i<>0 -> isp:=0 ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H1.
    + drop. exact H2.
    + drop. exact H3.
    + drop. exact H4.
    + drop. exact H5.
    + drop. exact H6.
    + drop. lia.
    + drop. prove_i_lt_n.
    + drop. assert (Hne : (i + 1 <> 0)%Z) by lia; apply Z.quot_pos; lia.
    + drop. assert (Hq : (n_pre ÷ (i+1) <= n_pre)%Z) by (apply Z.quot_le_upper_bound; lia); lia.
    + drop. exact H11.
    + drop. intros Hd. exfalso. lia.
    + drop. intros _.
      pose proof (H13 H11) as [d3 [[[Ha1 Ha2] Ha3] Hc]].
      exists d3. repeat split; [exact Ha1 | exact Ha2 | lia | exact Hc].
Qed.

(* ===== entail_wit_2_4 : isp=1, n%i<>0 -> isp:=1 ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Proof.
  intros y_pre x_pre n_pre d_2 isp i. pre_process. Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H1.
    + drop. exact H2.
    + drop. exact H3.
    + drop. exact H4.
    + drop. exact H5.
    + drop. exact H6.
    + drop. lia.
    + drop. prove_i_lt_n.
    + drop. assert (Hne : (i + 1 <> 0)%Z) by lia; apply Z.quot_pos; lia.
    + drop. assert (Hq : (n_pre ÷ (i+1) <= n_pre)%Z) by (apply Z.quot_le_upper_bound; lia); lia.
    + drop. exact H11.
    + drop.
      (* (1=1) -> forall d, 2<=d /\ d<i+1 -> n_pre % d <> 0 *)
      intros _ d Hd.
      assert (Hdi : (d <= i)%Z) by lia.
      assert (Hcases : (d < i \/ d = i)%Z) by lia.
      destruct Hcases as [Hlt | Heq].
      * apply (H12 H11 d). split; [lia | exact Hlt].
      * subst d. exact H.
    + drop. intros Hd. exfalso. lia.
Qed.

(* ===== entail_wit_5 : isp=1 exit -> prime n_pre ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_5 : p150_x_or_y_entail_wit_5.
Proof.
  intros y_pre x_pre n_pre d_3 isp i. pre_process.
  assert (Hp : prime n_pre).
  {
    assert (Hall : forall d, (2 <= d /\ d < i)%Z -> Z.rem n_pre d <> 0) by exact (H11 H10).
    assert (Hne : (i <> 0)%Z) by lia.
    assert (Hipos : (0 < i)%Z) by lia.
    assert (Hnpos : (0 <= n_pre)%Z) by lia.
    pose proof (Z.quot_rem n_pre i Hne) as Hqr.
    pose proof (Z.rem_bound_pos n_pre i Hnpos Hipos) as [Hrem0 Hrem1].
    assert (Hsq : (n_pre < i * i)%Z) by nia.
    assert (Hile : (0 <= i)%Z) by lia.
    assert (Hsqrt : (Z.sqrt n_pre < i)%Z).
    { apply (proj1 (Z.sqrt_lt_square n_pre i Hnpos Hile)). exact Hsq. }
    assert (Hno_div : forall d, (2 <= d < n_pre)%Z -> ~ Z.divide d n_pre).
    { intros d [Hd1 Hd2] Hdiv.
      destruct Hdiv as [q Hq].
      assert (Hdpos : (0 <= d)%Z) by lia.
      assert (Hdne : (d <> 0)%Z) by lia.
      assert (Hqpos : (0 <= q)%Z) by lia.
      assert (Hqne : (q <> 0)%Z) by lia.
      assert (Hqge2 : (2 <= q)%Z) by nia.
      assert (Hcases : (d <= q \/ q <= d)%Z) by lia.
      destruct Hcases as [Hle | Hge].
      - assert (Hdd : (d * d <= n_pre)%Z) by nia.
        assert (Hdle : (d <= Z.sqrt n_pre)%Z).
        { apply (proj1 (Z.sqrt_le_square n_pre d Hnpos Hdpos)). exact Hdd. }
        assert (Hm : Z.rem n_pre d = 0).
        { apply (proj2 (Z.rem_divide n_pre d Hdne)). unfold Z.divide. exists q. exact Hq. }
        apply (Hall d (conj Hd1 (Z.le_lt_trans d (Z.sqrt n_pre) i Hdle Hsqrt))). exact Hm.
      - assert (Hdivq : Z.divide q n_pre) by (unfold Z.divide; exists d; nia).
        assert (Hqq : (q * q <= n_pre)%Z) by nia.
        assert (Hqle : (q <= Z.sqrt n_pre)%Z).
        { apply (proj1 (Z.sqrt_le_square n_pre q Hnpos Hqpos)). exact Hqq. }
        assert (Hm : Z.rem n_pre q = 0).
        { apply (proj2 (Z.rem_divide n_pre q Hqne)). exact Hdivq. }
        apply (Hall q (conj Hqge2 (Z.le_lt_trans q (Z.sqrt n_pre) i Hqle Hsqrt))). exact Hm. }
    destruct (prime_dec n_pre) as [Hp' | Hnp].
    - exact Hp'.
    - exfalso.
      assert (Hn1 : (1 < n_pre)%Z) by lia.
      pose proof (not_prime_divide n_pre Hn1 Hnp) as [d0 [Hd01 Hd0div]].
      apply (Hno_div d0); [ lia | exact Hd0div ]. }
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H0.
    + drop. exact H1.
    + drop. exact H6.
    + drop. exact H7.
    + drop. exact H.
    + drop. exact H10.
    + drop. exact (H11 H10).
    + drop. exact Hp.
    + drop. unfold problem_150_spec. split.
      * intros _. reflexivity.
      * intros Hnp. exfalso. apply Hnp. exact Hp.
Qed.

(* ===== entail_wit_6 : isp=0 exit -> ~ prime n_pre ===== *)
Lemma proof_of_p150_x_or_y_entail_wit_6 : p150_x_or_y_entail_wit_6.
Proof.
  intros y_pre x_pre n_pre d_3 isp i. pre_process.
  (* H10:isp=0, H12:isp=0->exists d_3,(2<=d_3<n_pre /\ d_3<i)/\ n_pre%d_3=0, H13:isp=0 *)
  pose proof (H12 H10) as [d0 [[[Ha1 Ha2] Ha3] Hb]].
  assert (Hd0ne : (d0 <> 0)%Z) by lia.
  assert (Hdiv : Z.divide d0 n_pre).
  { apply (proj1 (Z.rem_divide n_pre d0 Hd0ne)). exact Hb. }
  assert (Hnp : ~ prime n_pre).
  { intros Hp. exfalso.
    pose proof (prime_divisors n_pre Hp d0 Hdiv) as Hc.
    destruct Hc as [He1 | [He2 | [He3 | He4]]]; lia. }
  Exists d0.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + drop. exact H0.
    + drop. exact H1.
    + drop. exact H6.
    + drop. exact H7.
    + drop. exact H.
    + drop. exact H10.
    + drop. exact Ha1.
    + drop. exact Ha2.
    + drop. exact Ha3.
    + drop. exact Hb.
    + drop. unfold problem_150_spec. split.
      * intros Hp. exfalso. apply Hnp. exact Hp.
      * intros _. reflexivity.
Qed.

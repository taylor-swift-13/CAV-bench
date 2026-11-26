Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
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
From SimpleC.EE.CAV.verify_20260720_06460325314_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
From SimpleC.EE.CAV.verify_20260720_06460325314_p075_is_multiply_prime Require Import p075_is_multiply_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p075_is_multiply_prime.
Local Open Scope sac.

(* ===== entail_wit_1: outer loop entry ===== *)

Lemma proof_of_is_multiply_prime_entail_wit_1_split_goal_1 : is_multiply_prime_entail_wit_1_split_goal_1.
Proof.
  intros a_pre PreH1 PreH2 PreH3.
  unfold mp_outer_inv. split.
  - lia.
  - exists (@nil Z).
    split; [apply Forall_nil |].
    split; [simpl; reflexivity |].
    split; [ replace (list_prod (@nil Z)) with 1 by reflexivity; lia |].
    intros k [Hk1 Hk2]. lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  left. pre_process. entailer!.
  eapply proof_of_is_multiply_prime_entail_wit_1_split_goal_1; eassumption.
Qed.

(* ===== entail_wit_3_1: outer preservation, inner exit (a%i <> 0) ===== *)

Lemma proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1 : is_multiply_prime_entail_wit_3_1_split_goal_1.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  destruct PreH2 as [Ha [l [Hforall [Hlen [Hprod Hk]]]]].
  unfold mp_outer_inv. split.
  - exact Ha.
  - exists l.
    split; [exact Hforall |].
    split; [exact Hlen |].
    split; [exact Hprod |].
    intros k [Hk1 Hk2].
    assert (Hcase : k < i \/ k = i) by lia.
    destruct Hcase as [Hklt | Hki].
    + exact (Hk k (conj Hk1 Hklt)).
    + subst k. left. exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1 : is_multiply_prime_entail_wit_3_1.
Proof.
  left. pre_process. entailer!.
  eapply proof_of_is_multiply_prime_entail_wit_3_1_split_goal_1; eassumption.
Qed.

(* ===== entail_wit_3_2: outer preservation, inner exit (a <= i) ===== *)

Lemma proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1 : is_multiply_prime_entail_wit_3_2_split_goal_1.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  destruct PreH3 as [Ha [l [Hforall [Hlen [Hprod Hk]]]]].
  unfold mp_outer_inv. split.
  - exact Ha.
  - exists l.
    split; [exact Hforall |].
    split; [exact Hlen |].
    split; [exact Hprod |].
    intros k [Hk1 Hk2].
    assert (Hcase : k < i \/ k = i) by lia.
    destruct Hcase as [Hklt | Hki].
    + exact (Hk k (conj Hk1 Hklt)).
    + subst k. right. exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2 : is_multiply_prime_entail_wit_3_2.
Proof.
  left. pre_process. entailer!.
  eapply proof_of_is_multiply_prime_entail_wit_3_2_split_goal_1; eassumption.
Qed.

(* ===== entail_wit_4: inner preservation ===== *)

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_1 : is_multiply_prime_entail_wit_4_split_goal_1.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  assert (Hineq : i <> 0) by lia.
  assert (Haeq0 : a = i * (a ÷ i)).
  { pose proof (Z.quot_rem a i Hineq) as Hr. rewrite PreH2 in Hr. lia. }
  remember (a ÷ i) as q in *.
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_2 : is_multiply_prime_entail_wit_4_split_goal_2.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  assert (Hineq : i <> 0) by lia.
  assert (Haeq0 : a = i * (a ÷ i)).
  { pose proof (Z.quot_rem a i Hineq) as Hr. rewrite PreH2 in Hr. lia. }
  remember (a ÷ i) as q in *.
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_3 : is_multiply_prime_entail_wit_4_split_goal_3.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  assert (Hineq : i <> 0) by lia.
  assert (Haeq0 : a = i * (a ÷ i)).
  { pose proof (Z.quot_rem a i Hineq) as Hr. rewrite PreH2 in Hr. lia. }
  remember (a ÷ i) as q in *.
  nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_split_goal_4 : is_multiply_prime_entail_wit_4_split_goal_4.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  destruct PreH3 as [Ha [l [Hforall [Hlen [Hprod Hk]]]]].
  assert (Hineq : i <> 0) by lia.
  assert (Haeq0 : a = i * (a ÷ i)).
  { pose proof (Z.quot_rem a i Hineq) as Hr. rewrite PreH2 in Hr. lia. }
  remember (a ÷ i) as q in *.
  assert (Hidiva : (i | a)).
  { apply (proj1 (Z.rem_divide a i Hineq)). exact PreH2. }
  assert (Hpi : prime i).
  { apply prime_alt. split.
    - lia.
    - intros n [Hn1 Hn2] Hndiv.
      assert (Hndiva : (n | a)).
      { destruct Hndiv as [q1 Hq1]. destruct Hidiva as [q2 Hq2].
        exists (q1 * q2). subst i. nia. }
      assert (Hnne : n <> 0) by lia.
      assert (Hnlt : n < a) by lia.
      assert (Hrange : 2 <= n < i) by lia.
      destruct (Hk n Hrange) as [Hremn | Hlea].
      + exfalso. apply Hremn. apply (proj2 (Z.rem_divide a n Hnne)). exact Hndiva.
      + lia. }
  assert (Hlpa : forall l1 l2 : list Z, list_prod (app l1 l2) = list_prod l1 * list_prod l2).
  { intros l1; induction l1 as [|h l1' IHl1]; intros l2; cbn [list_prod app].
    - lia.
    - rewrite IHl1. nia. }
  unfold mp_outer_inv. split.
  - nia.
  - exists (app l (cons i (@nil Z))).
    split; [ apply Forall_app; split; [exact Hforall | apply Forall_cons; [exact Hpi | apply Forall_nil]] |].
    split; [ rewrite length_app; simpl; lia |].
    split; [ rewrite Hlpa; cbn [list_prod]; rewrite Hprod, Haeq0; nia |].
    intros k [Hk1 Hk2].
    destruct (Hk k (conj Hk1 Hk2)) as [Hrem | Hle].
    + left.
      assert (Hkne : k <> 0) by lia.
      assert (Hna : ~ (k | a)).
      { intro Hd. apply (proj2 (Z.rem_divide a k Hkne)) in Hd. contradiction. }
      intro Hc. apply (proj1 (Z.rem_divide q k Hkne)) in Hc.
      apply Hna. rewrite Haeq0. destruct Hc as [r Hr]. rewrite Hr. exists (i * r). nia.
    + right. nia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4 : is_multiply_prime_entail_wit_4.
Proof.
  left. pre_process. entailer!.
  all: try (eapply proof_of_is_multiply_prime_entail_wit_4_split_goal_1; eassumption);
      try (eapply proof_of_is_multiply_prime_entail_wit_4_split_goal_2; eassumption);
      try (eapply proof_of_is_multiply_prime_entail_wit_4_split_goal_3; eassumption);
      try (eapply proof_of_is_multiply_prime_entail_wit_4_split_goal_4; eassumption).
Qed.

(* ===== return_wit_2: return 1 (num = 2) -> a_pre is product of 3 primes ===== *)

Lemma proof_of_is_multiply_prime_return_wit_2_split_goal_1 : is_multiply_prime_return_wit_2_split_goal_1.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  destruct PreH3 as [Ha [l [Hforall [Hlen [Hprod Hk]]]]].
  assert (Hpa : prime a).
  { apply prime_alt. split.
    - lia.
    - intros n [Hn1 Hn2] Hndiv.
      assert (Hnne : n <> 0) by lia.
      destruct Hndiv as [m Hm].
      assert (Hm2 : 2 <= m) by nia.
      assert (Hmlt : m < a) by nia.
      assert (Hni_or_mi : n < i \/ m < i).
      { assert (Hnm : n <= m \/ m < n) by lia.
        destruct Hnm as [Hnm | Hnm].
        - left. nia.
        - right. nia. }
      destruct Hni_or_mi as [Hd | Hd].
      + assert (Hkn : Z.rem a n <> 0 \/ a <= n) by (apply Hk; lia).
        destruct Hkn as [Hr | Hle].
        * exfalso. apply Hr. apply (proj2 (Z.rem_divide a n Hnne)). exists m. exact Hm.
        * lia.
      + assert (Hmne : m <> 0) by lia.
        assert (Hmdiv : (m | a)) by (exists n; nia).
        assert (Hkm : Z.rem a m <> 0 \/ a <= m) by (apply Hk; lia).
        destruct Hkm as [Hr | Hle].
        * exfalso. apply Hr. apply (proj2 (Z.rem_divide a m Hmne)). exact Hmdiv.
        * lia. }
  assert (Hl2 : length l = 2%nat).
  { assert (HZ : Z.of_nat (length l) = 2) by (rewrite Hlen; exact PreH1).
    replace 2 with (Z.of_nat 2%nat) in HZ by reflexivity.
    apply Nat2Z.inj in HZ. exact HZ. }
  destruct l as [|p1 l1].
  - simpl in Hl2. discriminate.
  - destruct l1 as [|p2 l2].
    + simpl in Hl2. discriminate.
    + destruct l2 as [|p3 l3].
      * assert (Hp1 : prime p1) by (inversion Hforall; assumption).
        assert (Hp2 : prime p2) by (inversion Hforall as [|? ? ? Hr]; inversion Hr; assumption).
        unfold problem_75_spec_z. split.
        -- intros _. exists p1, p2, a.
           split; [exact Hp1 |]. split; [exact Hp2 |]. split; [exact Hpa |].
           rewrite Hprod. cbn [list_prod]. nia.
        -- intros _ H. discriminate.
      * simpl in Hl2. exfalso. lia.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  pre_process. entailer!.
  eapply proof_of_is_multiply_prime_return_wit_2_split_goal_1; eassumption.
Qed.

(* ===== return_wit_1: return 0 (num <> 2) -> a_pre is NOT product of 3 primes ===== *)

Lemma proof_of_is_multiply_prime_return_wit_1_split_goal_1 : is_multiply_prime_return_wit_1_split_goal_1.
Proof.
  intros a_pre i a num PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  destruct PreH3 as [Ha [l [Hforall [Hlen [Hprod Hk]]]]].
  assert (Hpa : prime a).
  { apply prime_alt. split.
    - lia.
    - intros n [Hn1 Hn2] Hndiv.
      assert (Hnne : n <> 0) by lia.
      destruct Hndiv as [m Hm].
      assert (Hm2 : 2 <= m) by nia.
      assert (Hmlt : m < a) by nia.
      assert (Hni_or_mi : n < i \/ m < i).
      { assert (Hnm : n <= m \/ m < n) by lia.
        destruct Hnm as [Hnm | Hnm].
        - left. nia.
        - right. nia. }
      destruct Hni_or_mi as [Hd | Hd].
      + assert (Hkn : Z.rem a n <> 0 \/ a <= n) by (apply Hk; lia).
        destruct Hkn as [Hr | Hle].
        * exfalso. apply Hr. apply (proj2 (Z.rem_divide a n Hnne)). exists m. exact Hm.
        * lia.
      + assert (Hmne : m <> 0) by lia.
        assert (Hmdiv : (m | a)) by (exists n; nia).
        assert (Hkm : Z.rem a m <> 0 \/ a <= m) by (apply Hk; lia).
        destruct Hkm as [Hr | Hle].
        * exfalso. apply Hr. apply (proj2 (Z.rem_divide a m Hmne)). exact Hmdiv.
        * lia. }
  assert (Hlpa : forall l1 l2 : list Z, list_prod (app l1 l2) = list_prod l1 * list_prod l2).
  { intros l1; induction l1 as [|h l1' IHl1]; intros l2; cbn [list_prod app].
    - lia.
    - rewrite IHl1. nia. }
  assert (Huf : forall xs ys : list Z, Forall prime xs -> Forall prime ys ->
    list_prod xs = list_prod ys -> length xs = length ys).
  { assert (Hpil : forall p ys, prime p -> Forall prime ys -> (p | list_prod ys) ->
      exists ys1 ys2, ys = app ys1 (app (cons p (@nil Z)) ys2)).
    { intros p ys Hp. induction ys as [|y ys' IH]; intros Hfa Hd.
      - destruct Hd as [q Hq]. cbn [list_prod] in Hq.
        exfalso. pose proof (prime_ge_2 p Hp) as Hp2.
        assert (Hcase : q <= 0 \/ 1 <= q) by lia.
        destruct Hcase as [Hqneg | Hqpos]; nia.
      - cbn [list_prod] in Hd. destruct (prime_mult p Hp y (list_prod ys') Hd) as [Hd1 | Hd2].
        + assert (Hy : prime y) by (eapply Forall_inv; eassumption).
          assert (Hpy : p = y).
          { destruct (prime_divisors y Hy p Hd1) as [H1 | [H2 | [H3 | H4]]].
            - pose proof (prime_ge_2 p Hp). lia.
            - pose proof (prime_ge_2 p Hp). lia.
            - exact H3.
            - pose proof (prime_ge_2 p Hp). pose proof (prime_ge_2 y Hy). lia. }
          subst y. exists (@nil Z), ys'. simpl. reflexivity.
        + assert (Hyf' : Forall prime ys') by (eapply Forall_inv_tail; eassumption).
          destruct (IH Hyf' Hd2) as [ys1 [ys2 Hys]].
          exists (cons y ys1), ys2. subst ys'. reflexivity. }
    intros xs; induction xs as [|x xs' IH]; intros ys Hfxs Hfys Heq.
    - cbn [list_prod] in Heq. destruct ys as [|y ys'].
      + reflexivity.
      + exfalso. cbn [list_prod] in Heq.
        assert (Hy : prime y) by (eapply Forall_inv; eassumption).
        pose proof (prime_ge_2 y Hy) as Hy2.
        assert (Hcase : list_prod ys' <= 0 \/ 1 <= list_prod ys') by lia.
        destruct Hcase as [Hneg | Hpos]; nia.
    - cbn [list_prod] in Heq. assert (Hpx : prime x) by (eapply Forall_inv; eassumption).
      assert (Hxs'f : Forall prime xs') by (eapply Forall_inv_tail; eassumption).
      assert (Hxdiv : (x | list_prod ys)) by (exists (list_prod xs'); lia).
      destruct (Hpil x ys Hpx Hfys Hxdiv) as [ys1 [ys2 Hys]].
      assert (Hx2 : 2 <= x) by (apply prime_ge_2; exact Hpx).
      assert (Heq2 : list_prod xs' = list_prod (app ys1 ys2)).
      { subst ys. rewrite !Hlpa in Heq. cbn [list_prod] in Heq. rewrite Hlpa.
        assert (Hxne : x <> 0) by lia.
        assert (Heq3 : x * list_prod xs' = x * (list_prod ys1 * list_prod ys2)) by nia.
        apply (proj1 (Z.mul_cancel_l _ _ _ Hxne)) in Heq3. exact Heq3. }
      assert (Hfys12 : Forall prime (app ys1 ys2)).
      { subst ys. apply Forall_app in Hfys as [Ha' Hb'].
        apply Forall_app in Hb' as [Hb' Hc']. apply Forall_app. split; assumption. }
      assert (HlenIH : length xs' = length (app ys1 ys2)) by exact (IH (app ys1 ys2) Hxs'f Hfys12 Heq2).
      subst ys. rewrite !length_app. simpl. lia. }
  unfold problem_75_spec_z. split.
  - intros H. exfalso. apply H. reflexivity.
  - intros [p1 [p2 [p3 [Hp1 [Hp2 [Hp3 Hpp]]]]]] Heq.
    apply PreH1.
    assert (Hfys : Forall prime (cons p1 (cons p2 (cons p3 (@nil Z))))).
    { repeat apply Forall_cons; try assumption. apply Forall_nil. }
    assert (Hfxs : Forall prime (app l (cons a (@nil Z)))).
    { apply Forall_app. split. exact Hforall. apply Forall_cons; [exact Hpa | apply Forall_nil]. }
    assert (Hpxs : list_prod (app l (cons a (@nil Z))) = list_prod (cons p1 (cons p2 (cons p3 (@nil Z))))).
    { rewrite Hlpa. cbn [list_prod]. rewrite <- Hprod. nia. }
    assert (Hlen_eq : length (app l (cons a (@nil Z))) = length (cons p1 (cons p2 (cons p3 (@nil Z))))).
    { apply (Huf (app l (cons a (@nil Z))) (cons p1 (cons p2 (cons p3 (@nil Z))))); assumption. }
    simpl in Hlen_eq.
    rewrite length_app in Hlen_eq. simpl in Hlen_eq.
    assert (Hlenl2 : length l = 2%nat) by lia.
    rewrite <- Hlen. rewrite Hlenl2. reflexivity.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  pre_process. entailer!.
  eapply proof_of_is_multiply_prime_return_wit_1_split_goal_1; eassumption.
Qed.

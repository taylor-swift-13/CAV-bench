Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import ListLib.
Require Import p120_maximum.

Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Local Ltac zlia := try (rewrite Zlength_correct in *; lia); lia.

Lemma sublist_self_Zlength {A: Type}:
  forall (l : list A),
    sublist 0 (Zlength l) l = l.
Proof.
  intros. apply sublist_self. reflexivity.
Qed.

Lemma Zlength_sublist_range {A: Type}:
  forall (l : list A) (a b : Z),
    0 <= a -> a <= b -> b <= Zlength l ->
    Zlength (sublist a b l) = b - a.
Proof.
  intros. rewrite Zlength_sublist by lia. lia.
Qed.

Lemma sublist_app_split {A: Type}:
  forall (l : list A) (m n : Z),
    0 <= m -> m <= n -> n <= Zlength l ->
    sublist 0 n l = sublist 0 m l ++ sublist m n l.
Proof.
  intros. apply sublist_split; lia.
Qed.

Lemma In_Znth {A: Type}:
  forall (x : A) (l : list A) (d : A),
    In x l -> exists i, 0 <= i < Zlength l /\ Znth i l d = x.
Proof.
  intros x l d Hin.
  apply In_nth with (d := d) in Hin.
  destruct Hin as [n [Hn Hnth]].
  exists (Z.of_nat n).
  split.
  - split.
    + apply Zle_0_nat.
    + rewrite Zlength_correct. lia.
  - unfold Znth. rewrite Nat2Z.id. exact Hnth.
Qed.

Lemma Znth_In {A: Type}:
  forall (l : list A) (i : Z) (d : A),
    0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros.
  apply nth_In with (n := Z.to_nat i) (d := d).
  rewrite Zlength_correct in H. lia.
Qed.

Lemma HdRel_firstn {A: Type}:
  forall (R : A -> A -> Prop) (x : A) (n : nat) (l : list A),
    HdRel R x l -> HdRel R x (firstn n l).
Proof.
  intros R x n l Hhd.
  destruct Hhd.
  - destruct n; simpl; constructor.
  - destruct n; simpl; constructor; auto.
Qed.

Lemma Sorted_firstn {A: Type}:
  forall (R : A -> A -> Prop) (n : nat) (l : list A),
    Sorted R l -> Sorted R (firstn n l).
Proof.
  intros R n l Hsort.
  revert n.
  induction Hsort; intros n.
  - destruct n; simpl; constructor.
  - destruct n; simpl; constructor; auto.
    apply HdRel_firstn. auto.
Qed.

Lemma Sorted_skipn {A: Type}:
  forall (R : A -> A -> Prop) (n : nat) (l : list A),
    Sorted R l -> Sorted R (skipn n l).
Proof.
  intros R n l Hsort.
  revert n.
  induction Hsort; intros n.
  - destruct n; simpl; constructor.
  - destruct n; simpl; auto.
Qed.

Lemma Sorted_sublist {A: Type}:
  forall (R : A -> A -> Prop) (l : list A) (a b : Z),
    Sorted R l ->
    (forall x y z, R x y -> R y z -> R x z) ->
    0 <= a -> a <= b -> b <= Zlength l ->
    Sorted R (sublist a b l).
Proof.
  intros R l a b Hsort Htrans Ha Hab Hbl.
  unfold sublist.
  apply Sorted_skipn.
  apply Sorted_firstn.
  auto.
Qed.

Lemma Sorted_Znth_le {A: Type}:
  forall (R : A -> A -> Prop) (l : list A) (i j : Z) (d : A),
    Sorted R l ->
    (forall x y z, R x y -> R y z -> R x z) ->
    (forall x, R x x) ->
    0 <= i -> i <= j -> j < Zlength l ->
    R (Znth i l d) (Znth j l d).
Proof.
  intros R l i j d Hsort Htrans Href Hi Hij Hj.
  revert i j Hi Hij Hj.
  induction l as [| x l' IH].
  - rewrite Zlength_nil. lia.
  - intros i j Hi Hij Hj. rewrite Zlength_cons in Hj.
    destruct (Z.eq_dec j 0) as [Hj0 | Hj0].
    + subst j. assert (i = 0) by lia. subst i. apply Href.
    + assert (0 < j) by lia.
      destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
      * subst i. rewrite Znth0_cons. rewrite Znth_cons; try lia.
        pose proof (@Sorted_extends A R Htrans x l' Hsort) as Hforall.
        rewrite Forall_forall in Hforall.
        apply Hforall. apply Znth_In. lia.
      * assert (0 < i) by lia.
        rewrite !Znth_cons; try lia.
        apply IH; try (inversion Hsort; auto); lia.
Qed.

Lemma sublist_Znth {A: Type}:
  forall (l : list A) (lo hi i : Z) (d : A),
    0 <= lo -> 0 <= i -> lo + i < hi -> hi <= Zlength l ->
    Znth i (sublist lo hi l) d = Znth (lo + i) l d.
Proof.
  intros.
  unfold sublist, Znth.
  rewrite nth_skipn.
  rewrite Z2Nat.inj_add by lia.
  rewrite nth_firstn; auto.
  assert (H3: (Z.to_nat (lo + i) < Z.to_nat hi)%nat).
  { apply (proj1 (Z2Nat.inj_lt (lo + i) hi ltac:(lia) ltac:(lia))).
    lia. }
  rewrite Z2Nat.inj_add in H3 by lia.
  exact H3.
Qed.

Lemma sublist_full_split {A: Type}:
  forall (l : list A) (k : Z),
    0 <= k <= Zlength l ->
    l = sublist 0 (Zlength l - k) l ++ sublist (Zlength l - k) (Zlength l) l.
Proof.
  intros l k [Hk Hkn].
  rewrite <- (sublist_self l (Zlength l)) at 1 by reflexivity.
  rewrite sublist_split with (lo := 0) (hi := Zlength l) (mid := Zlength l - k) at 1;
    [reflexivity | rewrite Zlength_correct in *; lia | rewrite Zlength_correct in *; lia].
Qed.

Lemma problem_120_spec_last_k_sorted :
  forall (input sorted : list Z) (k : Z),
    0 <= k -> k <= Zlength input ->
    Zlength sorted = Zlength input ->
    Sorted Z.le sorted ->
    Permutation input sorted ->
    problem_120_spec input k (sublist (Zlength input - k) (Zlength input) sorted).
Proof.
  intros input sorted k Hk Hkn Hlen Hsort Hperm.
  unfold problem_120_spec.
  assert (Hpos_in: 0 <= Zlength input) by apply Zlength_nonneg.
  split.
  { rewrite Zlength_sublist_range; try zlia; auto. }
  split.
  { apply Sorted_sublist.
    - exact Hsort.
    - apply Z.le_trans.
    - rewrite Zlength_correct in *; lia.
    - rewrite Zlength_correct in *; lia.
    - rewrite Hlen; lia. }
  exists (sublist 0 (Zlength input - k) sorted).
  split.
  { assert (Hsplit : sorted = sublist 0 (Zlength input - k) sorted ++ sublist (Zlength input - k) (Zlength input) sorted).
    { rewrite <- Hlen. apply sublist_full_split. split; auto. rewrite Hlen; auto. }
    assert (Permutation (sublist (Zlength input - k) (Zlength input) sorted ++ sublist 0 (Zlength input - k) sorted) sorted).
    { rewrite Hsplit at 3. apply Permutation_app_swap. }
    apply Permutation_trans with (l' := sorted); auto.
    apply Permutation_sym; auto. }
  intros x y Hx Hy.
  apply In_Znth with (d := 0) in Hx.
  apply In_Znth with (d := 0) in Hy.
  destruct Hx as [i [Hi Hxi]].
  destruct Hy as [j [Hj Hyj]].
  rewrite sublist_Znth with (d := 0) in Hxi; try lia.
  rewrite sublist_Znth with (d := 0) in Hyj; try lia.
  assert (Hi' : 0 <= i < k) by (rewrite Zlength_sublist_range in Hi; lia).
  assert (Hj' : 0 <= j < Zlength input - k) by (rewrite Zlength_sublist_range in Hj; lia).
  subst x y.
  apply Sorted_Znth_le.
  - exact Hsort.
  - exact Z.le_trans.
  - exact Z.le_refl.
  - exact (proj1 Hj').
  - apply Z.le_trans with (m := Zlength input - k).
    + apply Z.lt_le_incl. exact (proj2 Hj').
    + rewrite <- Z.add_0_r at 1.
      apply (proj1 (Z.add_le_mono_l 0 i (Zlength input - k))).
      exact (proj1 Hi').
  - assert (Heq: (Zlength input - k) + k = Zlength input).
    { rewrite Zlength_correct in *; lia. }
    assert (Hlt: (Zlength input - k) + i < (Zlength input - k) + k).
    { apply (proj1 (Z.add_lt_mono_l i k (Zlength input - k))). exact (proj2 Hi'). }
    rewrite Heq in Hlt.
    rewrite Hlen. exact Hlt.
Qed.

Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Lists.List Lia.
Require Import p067_fruit_distribution.
Require Import common_case_formal_lib.
Lemma test :
  forall (s_apples s_oranges : list Z),
    s_apples <> nil -> s_oranges <> nil ->
    all_digits_z s_apples -> all_digits_z s_oranges ->
    let l := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
    fruit_final_num1 l = parse_digits s_apples.
Proof.
  intros. unfold l in *. unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  destruct (fruit_final_nums_correct s_apples s_oranges H H0 H1 H2) as [Hn1 [Hn2 Hcur]].
  rewrite Hn1, Hcur.
  assert (H3: parse_digits s_apples <? 0 = false).
  { apply Z.ltb_ge. apply parse_digits_nonneg; auto. }
  Show.
  rewrite H3. Show. simpl. Show. auto.
  Show. Admitted.

Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition zlength {A} (xs : list A) : Z := Z.of_nat (length xs).

Definition string_length (s : list Z) : Z := zlength s.

Definition c_string (s : list Z) : list Z := s ++ [0].

Definition valid_char_z_7 (c : Z) : Prop :=
  0 <= c <= 127.

Definition valid_string (s : list Z) : Prop :=
  Forall (fun c => valid_char_z_7 c /\ c <> 0) s.

Definition contains_substring_payload_z_7 (payload needle : list Z) : Prop :=
  exists prefix suffix, payload = prefix ++ needle ++ suffix.

Definition strstr_result (haystack needle : list Z) (ret s1 : Z) : Prop :=
  (exists prefix suffix,
      haystack = prefix ++ needle ++ suffix /\
      ret = s1 + string_length prefix) \/
  (~ contains_substring_payload_z_7 haystack needle /\ ret = 0).

Definition row_well_formed_z_7 (row : list Z) : Prop :=
  exists payload,
    row = c_string payload /\
    valid_string payload /\
    string_length payload + 1 < 2147483647.

Fixpoint rows_well_formed_aux_z_7 (rows : list (list Z)) : Prop :=
  match rows with
  | [] => True
  | row :: rest =>
      row_well_formed_z_7 row /\ rows_well_formed_aux_z_7 rest
  end.

Definition rows_well_formed_7 (rows : list (list Z)) (n : Z) : Prop :=
  zlength rows = n /\
  rows_well_formed_aux_z_7 rows.

Definition row_contains_substring_z_7 (row : list Z) (needle : list Z) : Prop :=
  exists payload,
    row = c_string payload /\
    contains_substring_payload_z_7 payload needle.

Inductive filtered_rows_spec_z_7 : list (list Z) -> list Z -> list (list Z) -> Prop :=
| filtered_rows_spec_nil :
    forall needle,
      filtered_rows_spec_z_7 nil needle nil
| filtered_rows_spec_keep :
    forall row rows needle out,
      row_contains_substring_z_7 row needle ->
      filtered_rows_spec_z_7 rows needle out ->
      filtered_rows_spec_z_7 (row :: rows) needle (row :: out)
| filtered_rows_spec_drop :
    forall row rows needle out,
      ~ row_contains_substring_z_7 row needle ->
      filtered_rows_spec_z_7 rows needle out ->
      filtered_rows_spec_z_7 (row :: rows) needle out.

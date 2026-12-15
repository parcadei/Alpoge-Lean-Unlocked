module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602
public import P.ExistsUniformTraceBound_M57606

@[expose] public section

namespace w_arith.AbelianHeights_1

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem computable_list_take {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem computable_beq [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (is_admissible_polynomial_family.computable_ite (is_admissible_polynomial_family.computable_pred_eq hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem computable_bool_and {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem computable_bool_or {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem computable_bool_not {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem computable_list_all {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (is_admissible_polynomial_family.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem computable_list_contains {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (is_admissible_polynomial_family.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem computable_ite_eq {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  is_admissible_polynomial_family.computable_ite (is_admissible_polynomial_family.computable_pred_eq hi hj) hf hg

@[fun_prop] private theorem computable_nat_add_3 {f g : α → polynomial_part} (hf : Computable f)
    (hg : Computable g) : Computable fun a => polynomial_part.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem computable_polynomial_counterexample {f : α → polynomial_part} (hf : Computable f) :
    Computable fun a => polynomial_part.exi_106 (f a) := by
  unfold polynomial_part.exi_106; fun_prop

@[fun_prop] private theorem computable_polynomial_part_binary {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => polynomial_part.combine_exponent_lists (f a) (g a) := by
  unfold polynomial_part.combine_exponent_lists; fun_prop

@[fun_prop] private theorem com_126 {f g : α → polynomial_part} (hf : Computable f)
    (hg : Computable g) : Computable fun a => polynomial_part.mul (f a) (g a) := by
  unfold polynomial_part.mul; fun_prop

@[fun_prop] private theorem computable_polynomial_const {f : α → ℤ} (hf : Computable f) :
    Computable fun a => polynomial_part.const (f a) := by
  unfold polynomial_part.const; fun_prop

private theorem polynomial_pow_eq_iterate_mul (p : polynomial_part) (k : ℕ) :
    polynomial_part.pow p k = (polynomial_part.mul p)^[k] (polynomial_part.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem computable_polynomial_part_pow {f : α → polynomial_part} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => polynomial_part.pow (f a) (k a) :=
  (is_admissible_polynomial_family.iterate (h := fun a => polynomial_part.mul (f a)) (by fun_prop) hk
    (computable_polynomial_const (Computable.const 1))).of_eq fun a => (polynomial_pow_eq_iterate_mul _ _).symm

@[fun_prop] private theorem computable_polynomial_lattice_realization {f : α → ℕ} (hf : Computable f) :
    Computable fun a => polynomial_part.exists_complex_lattice_realization (f a) := by
  unfold polynomial_part.exists_complex_lattice_realization; fun_prop

@[fun_prop] private theorem computable_polynomial_partial_bound {i : α → ℕ} {f : α → polynomial_part} (hi : Computable i)
    (hf : Computable f) : Computable fun a => polynomial_part.bounded_of_pderiv_relations (i a) (f a) := by
  unfold polynomial_part.bounded_of_pderiv_relations; fun_prop

@[fun_prop] private theorem computable_polynomial_trunc {n : α → ℕ} {f : α → polynomial_part} (hn : Computable n)
    (hf : Computable f) : Computable fun a => polynomial_part.trunc (n a) (f a) := by
  unfold polynomial_part.trunc; fun_prop

@[fun_prop] private theorem computable_polynomial_coordinate_sum {f : α → List (polynomial_part × polynomial_part)}
    (hf : Computable f) : Computable fun a => polynomial_part.weierstrass_sum_sub_coordinates (f a) := by
  unfold polynomial_part.weierstrass_sum_sub_coordinates; fun_prop

@[fun_prop] private theorem computable_polynomial_part_unary {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => polynomial_part.exists_taylor_dominance (f a) := by
  unfold polynomial_part.exists_taylor_dominance; fun_prop

@[fun_prop] private theorem computable_shift_polynomial_part {n : α → ℕ} {l : α → List ℤ}
    {f : α → polynomial_part} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => polynomial_part.shift_polynomial_part (n a) (l a) (f a) := by
  unfold polynomial_part.shift_polynomial_part; fun_prop

@[fun_prop] private theorem computable_projective_coefficient {n : α → ℕ} {f : α → polynomial_part} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => polynomial_part.projective_coefficient (n a) (f a) (e a) := by
  unfold polynomial_part.projective_coefficient; fun_prop

@[fun_prop] private theorem computable_compare_polynomial_parts {n : α → ℕ} {f g : α → polynomial_part} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => polynomial_part.compare_polynomial_parts (n a) (f a) (g a) := by
  unfold polynomial_part.compare_polynomial_parts; fun_prop

@[fun_prop] private theorem computable_check_polynomial_part {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → polynomial_part} (hn : Computable n) (h_loc_2816 : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => polynomial_part.check_polynomial_part (n a) (ok a) (f a) := by
  unfold polynomial_part.check_polynomial_part; fun_prop

@[fun_prop] private theorem computable_matrix_entries {n : α → ℕ} {f : α → polynomial_part} (hn : Computable n)
    (hf : Computable f) : Computable fun a => polynomial_part.size (n a) (f a) := by
  unfold polynomial_part.size; fun_prop

theorem computable_list_condition : polynomial_lifting_condition_16 :=
  ⟨computable_nat_add_3 Computable.fst Computable.snd, computable_polynomial_counterexample Computable.id,
    com_126 Computable.fst Computable.snd, computable_polynomial_part_pow Computable.fst Computable.snd,
    computable_polynomial_const Computable.id, computable_polynomial_lattice_realization Computable.id,
    computable_polynomial_partial_bound Computable.fst Computable.snd, computable_polynomial_trunc Computable.fst Computable.snd,
    computable_polynomial_coordinate_sum Computable.id, by fun_prop, by fun_prop, by fun_prop,
    computable_matrix_entries Computable.fst Computable.snd⟩

end w_arith.AbelianHeights_1


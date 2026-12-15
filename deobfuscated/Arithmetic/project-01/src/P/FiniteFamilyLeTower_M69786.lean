import P.Core_M63954

namespace NumberFieldEmbeddings_1.Closed_1

open IdealMatrices ArithmeticAnalysis LinearIndependenceBounds MatrixSubmodules_4

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [IterateUpperBound H s x i] [IterateUpperBound H s y j]
  [IterateUpperBound H s z k] [IterateUpperBound H s u l] [IterateUpperBound H s v m] [IterateUpperBound H s w n] [ArithmeticHypotheses H fun _ => e] [ArithmeticHypotheses H E] [WeightedLevelRepresentation H C]

instance : IterateUpperBound H s (polynomial_order_bound x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold polynomial_order_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (period_degree_bound_1 x y z u) (max i (max j (max k l)) + 26) := .iterate_upper_bound_of_four_bounds x y z u fun _ => by
  unfold period_degree_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (number_field_polynomial_degree_bound x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold number_field_polynomial_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (list_complexity_bound_1 x) (i + 12) := .iterate_upper_bound_add x fun _ => by
  unfold list_complexity_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (list_size_bound x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold list_size_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (separated_basis_degree_bound x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold separated_basis_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (list_computation_bound E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold list_computation_bound polynomial_complexity_bound_of_sequence
  have : IterateUpperBound H t (list_size_bound x y z) _ := inferInstance
  have (q) (k : rooted_direction_relation H t q) := IterateUpperBound.value_1 (H := H) (s := t) (x := k.val) (y := separated_basis_degree_bound x y (list_size_bound x y z))
    (C := fun k => NumberFieldPolynomials_6.bound (E k))
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (computation_limit E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold computation_limit
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (polynomial_complexity_bound_10 x y z u) (max i (max j (max k l)) + 10) := .iterate_upper_bound_of_four_bounds x y z u fun _ => by
  unfold polynomial_complexity_bound_10
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (scaled_integral_degree_bound x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .iterate_upper_bound_six_inputs x y z u v w fun _ => by
  unfold scaled_integral_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (polynomial_complexity_bound_of_double_sum e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .iterate_upper_bound_step x y z u v fun t => by
  intro _ _ _ _ _
  unfold polynomial_complexity_bound_of_double_sum
  extract_lets n'
  have : IterateUpperBound H t n' _ := inferInstance
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (elimination_height_bound x y z u) (max i (max j (max k l)) + 19) := .iterate_upper_bound_of_four_bounds x y z u fun t => by
  intro _ _ _ _
  unfold elimination_height_bound
  extract_lets B'
  have : IterateUpperBound H t B' _ := inferInstance
  rw [sum_integer_tuple_lengths]
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (iterated_family_bound e C x y z u) (max i (max j (max k l)) + 128) := .iterate_upper_bound_of_four_bounds x y z u fun t => by
  intro _ _ _ _
  unfold iterated_family_bound
  extract_lets d' c'
  have : IterateUpperBound H t d' _ := inferInstance
  have : IterateUpperBound H t c' _ := inferInstance
  exact .hei_100 inferInstance (by decide)

theorem pullback_blowup_step_bound : IterateUpperBound H s (pullback_blowup_step e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    IterateUpperBound H s (pullback_blowup_step e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold pullback_blowup_step
  exact ⟨.lift₃ x y z fun _ => .hei_100 inferInstance (by decide), .lift₃ x y z fun _ => .hei_100 inferInstance (by decide)⟩

theorem finite_family_le_tower (g : Num_100 H) (a d : ℕ) : torsionBound_1 e C a d ≤ jump_1 H (a + d) := by
  have ⟨_, _⟩ : IterateUpperBound H (a + d) a 0 ∧ IterateUpperBound H (a + d) d 0 := ⟨.exists_valuation_adapted_coordinates le_self_add, .exists_valuation_adapted_coordinates le_add_self⟩
  unfold torsionBound_1
  extract_lets G
  have o : IterateUpperBound H (a + d) G 10 := .hei_100 inferInstance (by decide)
  have one : IterateUpperBound H (a + d) 1 10 := .hei_100 inferInstance (by decide)
  refine (IterateUpperBound.iterate (P := fun j (p : ℕ × ℕ) => IterateUpperBound H (a + d) p.1 j ∧ IterateUpperBound H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.le_jump_of_two_iterate_bounds g inferInstance (by decide)
  have := o.hei_100 l
  simpa only [max_self] using pullback_blowup_step_bound (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end NumberFieldEmbeddings_1.Closed_1

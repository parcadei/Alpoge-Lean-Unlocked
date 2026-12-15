import P.CoordinatePowMemOfHomogeneousSystem_M91299

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def mul_vec_mem_valuation_ring (i j : Fin 4) : F := exists_integral_adjoint_separator E (u i) - exists_integral_adjoint_separator E (u j)
def zero_free_polydisc_iff_ring_bifiltration (i j : Fin 4) : F := mul_vec_mem_valuation_ring E u i j - (θ i - θ j)
def bilinear_mem_span_of_mem_span (i : Fin 4) : F := -u i / u 3
def gaussian_twist_jet : F := mul_vec_mem_valuation_ring E u 0 3 - mul_vec_mem_valuation_ring E u 1 3 + mul_vec_mem_valuation_ring E u 2 3
def exists_integral_commutator_expansion (x y : F) : F := x * E y - y * E x
def derivative_transformed_section (i j : Fin 4) : F := η i - η j + δ (zero_free_polydisc_iff_ring_bifiltration E u θ i j)
def intertwining_condition : F := exists_integral_commutator_expansion E (mul_vec_mem_valuation_ring E u 1 3) (mul_vec_mem_valuation_ring E u 2 3)
def NondegenerateAdjointRepresentation : F := δ (gaussian_twist_jet E u) * intertwining_condition E u - derivative_transformed_section E u θ η δ 1 3 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) +
  derivative_transformed_section E u θ η δ 2 3 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3)
def matrix_scalar : F := mul_vec_mem_valuation_ring E u 1 3 * derivative_transformed_section E u θ η δ 2 3 - mul_vec_mem_valuation_ring E u 2 3 * derivative_transformed_section E u θ η δ 1 3
def weighted_polynomial_submodule_of_lattice_pairs (i : Fin 4) : F := δ (bilinear_mem_span_of_mem_span u i) / bilinear_mem_span_of_mem_span u i - matrix_scalar E u θ η δ / intertwining_condition E u * mul_vec_mem_valuation_ring E u i 3
def distinguished_element : F := NondegenerateAdjointRepresentation E u θ η δ + intertwining_condition E u * gaussian_twist_jet E u * weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 0 / 7
def mutual_dependence_and_separation_1 : F := δ (bilinear_mem_span_of_mem_span u 0) / bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 1 3 - δ (bilinear_mem_span_of_mem_span u 1) / bilinear_mem_span_of_mem_span u 1 * mul_vec_mem_valuation_ring E u 0 3
def valuation_scalar : F := exists_integral_commutator_expansion E (mul_vec_mem_valuation_ring E u 1 3) (mul_vec_mem_valuation_ring E u 0 3) + mul_vec_mem_valuation_ring E u 0 3 * mul_vec_mem_valuation_ring E u 1 3 * (mul_vec_mem_valuation_ring E u 0 3 - mul_vec_mem_valuation_ring E u 1 3)
def hypersurface_coefficient_family : F := valuation_scalar E u - 6 / 7 * mul_vec_mem_valuation_ring E u 1 3 * zero_free_polydisc_iff_ring_bifiltration E u θ 0 3 ^ 2
def mixed_monomial_reconstruction : F := bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 / bilinear_mem_span_of_mem_span u 2 ^ 3
def derivation_bound_of_galois {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure IsHypersurfacePresentation : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  exists_rational_intertwiner_of_weight_vanishing : θ 0 + θ 2 = θ 1 + θ 3
  exists_unique_adic_variable_lift : η 0 + η 2 = η 1 + η 3
  algebraic_relation_of_cofinite_specializations : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem exists_admissible_scale_index {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem forall_reindexed_coordinates {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (derivation_bound_of_galois m x i) :=
  exists_admissible_scale_index h (exists_admissible_scale_index (h 1) (h 0) (h 3) (h 2)) (exists_admissible_scale_index (h 2) (h 3) (h 0) (h 1)) (exists_admissible_scale_index (h 3) (h 2) (h 1) (h 0))
theorem reindex_apply_2 {α : Type} (x : Fin 4 → α) (m i : Fin 4) : derivation_bound_of_galois m x i = x (derivation_bound_of_galois m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem derivation_coordinates_pairwise_distinct : ∀ m i j : Fin 4, i ≠ j → derivation_bound_of_galois m id i ≠ derivation_bound_of_galois m id j := by decide
theorem identity_index_at_zero : ∀ m : Fin 4, derivation_bound_of_galois m id 0 = m := by decide
namespace IsHypersurfacePresentation
variable (h : IsHypersurfacePresentation E u θ η)
include h
theorem derivation_bound_of_galois (m : Fin 4) : IsHypersurfacePresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) := by
  refine ⟨?_, forall_reindexed_coordinates (P := (· ≠ 0)) h.ne m, ?_, ?_, forall_reindexed_coordinates (P := fun x => E x = 0) h.algebraic_relation_of_cofinite_specializations m⟩ <;> fin_cases m <;>
    simp [distance_configuration_condition.derivation_bound_of_galois] <;>
    first | linear_combination h.sum | linear_combination h.exists_rational_intertwiner_of_weight_vanishing | linear_combination -h.exists_rational_intertwiner_of_weight_vanishing | linear_combination h.exists_unique_adic_variable_lift | linear_combination -h.exists_unique_adic_variable_lift
theorem symmetric_shear_conjugation (i : Fin 4) : bilinear_mem_span_of_mem_span u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem exists_commuting_adjoint_operator (i : Fin 4) : exists_integral_adjoint_separator E (bilinear_mem_span_of_mem_span u i) = mul_vec_mem_valuation_ring E u i 3 := by
  rw [bilinear_mem_span_of_mem_span, adjoint_order_div (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem period_growth_condition_1 (i : Fin 4) : E (bilinear_mem_span_of_mem_span u i) = bilinear_mem_span_of_mem_span u i * mul_vec_mem_valuation_ring E u i 3 := by rw [← h.exists_commuting_adjoint_operator, exists_integral_adjoint_separator, mul_div_cancel₀ _ (h.symmetric_shear_conjugation i)]
theorem der_111 (i : Fin 4) : E (u i) = u i * exists_integral_adjoint_separator E (u i) := by rw [exists_integral_adjoint_separator, mul_div_cancel₀ _ (h.ne i)]
theorem tendsto_inv_pow_at_top_zero : bilinear_mem_span_of_mem_span u 0 + bilinear_mem_span_of_mem_span u 1 + bilinear_mem_span_of_mem_span u 2 = 1 := by
  have := h.ne 3
  simp only [bilinear_mem_span_of_mem_span]; field_simp; linear_combination -h.sum
theorem intertwine_and_conjugate_hom : bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 0 3 + bilinear_mem_span_of_mem_span u 1 * mul_vec_mem_valuation_ring E u 1 3 + bilinear_mem_span_of_mem_span u 2 * mul_vec_mem_valuation_ring E u 2 3 = 0 := by
  simpa only [map_add, h.period_growth_condition_1, Derivation.map_one_eq_zero] using congrArg E h.tendsto_inv_pow_at_top_zero
theorem weighted_growth_inequality : bilinear_mem_span_of_mem_span u 0 * (E (mul_vec_mem_valuation_ring E u 0 3) + mul_vec_mem_valuation_ring E u 0 3 ^ 2) + bilinear_mem_span_of_mem_span u 1 * (E (mul_vec_mem_valuation_ring E u 1 3) + mul_vec_mem_valuation_ring E u 1 3 ^ 2) +
    bilinear_mem_span_of_mem_span u 2 * (E (mul_vec_mem_valuation_ring E u 2 3) + mul_vec_mem_valuation_ring E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.intertwine_and_conjugate_hom
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.period_growth_condition_1, map_zero] at this
  linear_combination this
theorem eval_translated_entry (i j : Fin 4) : E (zero_free_polydisc_iff_ring_bifiltration E u θ i j) = E (mul_vec_mem_valuation_ring E u i j) := by
  rw [zero_free_polydisc_iff_ring_bifiltration, map_sub, map_sub E (θ i), h.algebraic_relation_of_cofinite_specializations, h.algebraic_relation_of_cofinite_specializations, sub_zero, sub_zero]
theorem translated_term_eq_add_sub : zero_free_polydisc_iff_ring_bifiltration E u θ 0 3 = gaussian_twist_jet E u + zero_free_polydisc_iff_ring_bifiltration E u θ 1 3 - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3 := by
  simp only [zero_free_polydisc_iff_ring_bifiltration, gaussian_twist_jet]; linear_combination -h.exists_rational_intertwiner_of_weight_vanishing
theorem mixed_monomial_transform (m : Fin 4) : mixed_monomial_reconstruction (distance_configuration_condition.derivation_bound_of_galois m u) * valuation_scalar E (distance_configuration_condition.derivation_bound_of_galois m u) ^ 4 = mixed_monomial_reconstruction u * valuation_scalar E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.der_111, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.der_111, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((exists_integral_adjoint_separator E (u i) * (exists_integral_adjoint_separator E (u j) ^ 2 + E (exists_integral_adjoint_separator E (u j))) -
      exists_integral_adjoint_separator E (u j) * (exists_integral_adjoint_separator E (u i) ^ 2 + E (exists_integral_adjoint_separator E (u i)))) + (exists_integral_adjoint_separator E (u i) ^ 2 + E (exists_integral_adjoint_separator E (u i)) -
      (exists_integral_adjoint_separator E (u j) ^ 2 + E (exists_integral_adjoint_separator E (u j)))) * exists_integral_adjoint_separator E (u k) + (exists_integral_adjoint_separator E (u j) - exists_integral_adjoint_separator E (u i)) * (exists_integral_adjoint_separator E (u k) ^ 2 + E (exists_integral_adjoint_separator E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (exists_integral_adjoint_separator E (u i) * (exists_integral_adjoint_separator E (u j) ^ 2 + E (exists_integral_adjoint_separator E (u j))) -
        exists_integral_adjoint_separator E (u j) * (exists_integral_adjoint_separator E (u i) ^ 2 + E (exists_integral_adjoint_separator E (u i)))) * h.sum + (exists_integral_adjoint_separator E (u i) ^ 2 + E (exists_integral_adjoint_separator E (u i)) -
        (exists_integral_adjoint_separator E (u j) ^ 2 + E (exists_integral_adjoint_separator E (u j)))) * a1 + (exists_integral_adjoint_separator E (u j) - exists_integral_adjoint_separator E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : valuation_scalar E (distance_configuration_condition.derivation_bound_of_galois m u) = distance_configuration_condition.derivation_bound_of_galois m u 2 * valuation_scalar E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine exists_admissible_scale_index ?_ ?_ ?_ ?_ <;> simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, valuation_scalar, exists_integral_commutator_expansion, mul_vec_mem_valuation_ring, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => mixed_monomial_reconstruction (distance_configuration_condition.derivation_bound_of_galois m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine exists_admissible_scale_index ?_ ?_ ?_ ?_ <;> simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mixed_monomial_reconstruction, bilinear_mem_span_of_mem_span] <;> field_simp
end IsHypersurfacePresentation

theorem derivation_eq_on_transcendence_basis (h : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem matrix_condition_transport (h : WeightedFiberEstimate 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := dvd_of_common_eval_zero (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem exists_integral_sub_error (h : WeightedFiberEstimate 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := matrix_condition_transport h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem neg_error_mem_double (h : WeightedFiberEstimate 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [derivation_eq_on_transcendence_basis h] using exists_integral_sub_error h (x := 0) (by simp) b
theorem derivation_bound_of_indicator_decomposition (h : WeightedFiberEstimate 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := dvd_of_common_eval_zero (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem finite_criterion_of_number_field (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure WittCoordinateLift (x : F) : Prop extends IsHypersurfacePresentation E u θ η where
  two : w 2 < 1
  mem_valuation_subring : x ∈ w.valuationSubring
  exists_uniform_factorial_threshold : w (bilinear_mem_span_of_mem_span u 0) = w (x ^ 28)
  g1 : w (bilinear_mem_span_of_mem_span u 1) = 1
  g2 : w (bilinear_mem_span_of_mem_span u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (zero_free_polydisc_iff_ring_bifiltration E u θ 1 3) ≤ w 2
  p2 : w (zero_free_polydisc_iff_ring_bifiltration E u θ 2 3) ≤ w 2
  function_subring_on : w (x ^ 4 * gaussian_twist_jet E u) ≤ w 2
namespace WittCoordinateLift
variable [CharZero F] {x : F} (h : WittCoordinateLift E u θ η w x)
include h
omit [CharZero F] in
theorem inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ w.valuationSubring :=
  exists_inverse_with_denominator_1 (finite_criterion_of_number_field h.two w.map_one (valuation_subring_le_of_center_le (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem determinant_equations_of_local_bounds : w (mul_vec_mem_valuation_ring E u 1 3) = 1 := finite_criterion_of_number_field h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem evr_100 : w (mul_vec_mem_valuation_ring E u 2 3) = 1 := finite_criterion_of_number_field h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem ad_sq_sub_two_i_smul_ad_eq_zero : w (x ^ 4 * zero_free_polydisc_iff_ring_bifiltration E u θ 0 3) ≤ w 2 := by
  rw [h.toIsHypersurfacePresentation.translated_term_eq_add_sub, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.function_subring_on ((valuation_subring_le_of_center_le (pow_mem h.mem_valuation_subring 4) (mul_comm _ _)).trans h.p1))
    ((valuation_subring_le_of_center_le (pow_mem h.mem_valuation_subring 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * hypersurface_coefficient_family E u θ) ≤ w 8)
include hz
theorem valuation_intertwining_error_le : w (intertwining_condition E u - -(mul_vec_mem_valuation_ring E u 1 3 * mul_vec_mem_valuation_ring E u 2 3 * (mul_vec_mem_valuation_ring E u 2 3 - mul_vec_mem_valuation_ring E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := dvd_of_common_eval_zero h.exists_uniform_factorial_threshold.le
  obtain ⟨s, hs, e2⟩ := dvd_of_common_eval_zero h.ad_sq_sub_two_i_smul_ad_eq_zero
  obtain ⟨t, ht, spe_100⟩ := dvd_of_common_eval_zero hz
  have := h.mem_valuation_subring; have := h.inv_seven_mem_valuation_subring
  have distinguished_submodule : mul_vec_mem_valuation_ring E u 1 3 ∈ w.valuationSubring := h.determinant_equations_of_local_bounds.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine valuation_subring_le_of_center_le (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * mul_vec_mem_valuation_ring E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [hypersurface_coefficient_family, valuation_scalar, intertwining_condition, exists_integral_commutator_expansion] at spe_100 ⊢
    linear_combination mul_vec_mem_valuation_ring E u 1 3 * h.toIsHypersurfacePresentation.weighted_growth_inequality - (E (mul_vec_mem_valuation_ring E u 1 3) + mul_vec_mem_valuation_ring E u 1 3 ^ 2) * h.toIsHypersurfacePresentation.intertwine_and_conjugate_hom -
      (mul_vec_mem_valuation_ring E u 1 3 * E (mul_vec_mem_valuation_ring E u 0 3) - mul_vec_mem_valuation_ring E u 0 3 * E (mul_vec_mem_valuation_ring E u 1 3) + mul_vec_mem_valuation_ring E u 0 3 * mul_vec_mem_valuation_ring E u 1 3 * (mul_vec_mem_valuation_ring E u 0 3 - mul_vec_mem_valuation_ring E u 1 3)) * e1 -
      r * x ^ 21 * spe_100 - r * x ^ 20 * (6 / 7 * mul_vec_mem_valuation_ring E u 1 3) * (x ^ 4 * zero_free_polydisc_iff_ring_bifiltration E u θ 0 3 + 2 * s) * e2
theorem FreeGradedGenerators : w (intertwining_condition E u) = 1 := finite_criterion_of_number_field h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.determinant_equations_of_local_bounds, h.evr_100, finite_criterion_of_number_field h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [zero_free_polydisc_iff_ring_bifiltration]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.valuation_intertwining_error_le hz)
theorem scaled_corrections_mem_valuation_subring : x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) - mul_vec_mem_valuation_ring E u 2 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.mem_valuation_subring; have := h.inv_seven_mem_valuation_subring; have := exists_inverse_with_denominator_1 h.determinant_equations_of_local_bounds
  have distinguished_submodule : mul_vec_mem_valuation_ring E u 1 3 ∈ w.valuationSubring := h.determinant_equations_of_local_bounds.le
  have unit_subspace : mul_vec_mem_valuation_ring E u 2 3 ∈ w.valuationSubring := h.evr_100.le
  have valuation_index_type : intertwining_condition E u ∈ w.valuationSubring := (h.FreeGradedGenerators hz).le
  have matrix_entry_mem_valuation_ring : x ^ 7 * hypersurface_coefficient_family E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have valuation_matrix_structure : x ^ 4 * gaussian_twist_jet E u ∈ w.valuationSubring := h.function_subring_on.trans h.two.le
  have h_mem_716 : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : mul_vec_mem_valuation_ring E u 1 3 ≠ 0 := fun z => by simpa [z] using h.determinant_equations_of_local_bounds
  have c1 : x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7) = -(x ^ 7 * hypersurface_coefficient_family E u θ) -
      x ^ 7 * intertwining_condition E u - mul_vec_mem_valuation_ring E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * mul_vec_mem_valuation_ring E u 1 3 + mul_vec_mem_valuation_ring E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * gaussian_twist_jet E u + x ^ 4 * (mul_vec_mem_valuation_ring E u 1 3 - mul_vec_mem_valuation_ring E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [hypersurface_coefficient_family, valuation_scalar, intertwining_condition, exists_integral_commutator_expansion, gaussian_twist_jet, zero_free_polydisc_iff_ring_bifiltration, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) - mul_vec_mem_valuation_ring E u 2 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7) = (mul_vec_mem_valuation_ring E u 1 3)⁻¹ *
    (mul_vec_mem_valuation_ring E u 2 3 * (x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * gaussian_twist_jet E u) * intertwining_condition E u) by simp only [intertwining_condition, exists_integral_commutator_expansion]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (weighted_polynomial_submodule_of_lattice_pairs E u θ η δ' 1 - weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (distinguished_element E u θ η δ' - distinguished_element E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (NondegenerateAdjointRepresentation E u θ η δ' - NondegenerateAdjointRepresentation E u θ η δ) ≤ w 4) ∧ w (mutual_dependence_and_separation_1 E u δ' - mutual_dependence_and_separation_1 E u δ) ≤ w 2 * max 1 (w (mul_vec_mem_valuation_ring E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := dvd_of_common_eval_zero ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨tendsto_inv_pow_at_top_zero, _, e0⟩ := f (gaussian_twist_jet E u)
  obtain ⟨r1, _, e1⟩ := f (zero_free_polydisc_iff_ring_bifiltration E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (zero_free_polydisc_iff_ring_bifiltration E u θ 2 3)
  obtain ⟨add_le_mul_add_div, _, spe_100⟩ := f (bilinear_mem_span_of_mem_span u 0)
  obtain ⟨mul_pow_add_sq_le, _, finite_prime_condition_of_max_valuation_diff⟩ := f (bilinear_mem_span_of_mem_span u 1)
  obtain ⟨s1, _, f1⟩ := dvd_of_common_eval_zero h.p1
  obtain ⟨s2, _, f2⟩ := dvd_of_common_eval_zero h.p2
  obtain ⟨s0, _, pair_eq_code_of_equality⟩ := dvd_of_common_eval_zero h.function_subring_on
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := h.scaled_corrections_mem_valuation_subring hz
  have := h.mem_valuation_subring; have := h.inv_seven_mem_valuation_subring; have := exists_inverse_with_denominator_1 (h.FreeGradedGenerators hz)
  have distinguished_submodule : mul_vec_mem_valuation_ring E u 1 3 ∈ w.valuationSubring := h.determinant_equations_of_local_bounds.le
  have unit_subspace : mul_vec_mem_valuation_ring E u 2 3 ∈ w.valuationSubring := h.evr_100.le
  have valuation_index_type : intertwining_condition E u ∈ w.valuationSubring := (h.FreeGradedGenerators hz).le
  have M0 : intertwining_condition E u ≠ 0 := fun z => by simpa [z] using h.FreeGradedGenerators hz
  rw [h.toIsHypersurfacePresentation.eval_translated_entry] at e1 e2
  have d1 : derivative_transformed_section E u θ η δ' 1 3 = derivative_transformed_section E u θ η δ 1 3 + φ * E (mul_vec_mem_valuation_ring E u 1 3) + 4 * s1 * r1 := by
    simp only [derivative_transformed_section]; linear_combination e1 + 2 * r1 * f1
  have d2 : derivative_transformed_section E u θ η δ' 2 3 = derivative_transformed_section E u θ η δ 2 3 + φ * E (mul_vec_mem_valuation_ring E u 2 3) + 4 * s2 * r2 := by
    simp only [derivative_transformed_section]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (bilinear_mem_span_of_mem_span u i) = δ (bilinear_mem_span_of_mem_span u i) + φ * E (bilinear_mem_span_of_mem_span u i) + 2 * bilinear_mem_span_of_mem_span u i * r →
      δ' (bilinear_mem_span_of_mem_span u i) / bilinear_mem_span_of_mem_span u i = δ (bilinear_mem_span_of_mem_span u i) / bilinear_mem_span_of_mem_span u i + φ * mul_vec_mem_valuation_ring E u i 3 + 2 * r := fun {i r} e => by
    have := h.toIsHypersurfacePresentation.symmetric_shear_conjugation i
    rw [e, h.toIsHypersurfacePresentation.period_growth_condition_1]; field_simp
  have hypersurface_presentation_inr : matrix_scalar E u θ η δ' / intertwining_condition E u = matrix_scalar E u θ η δ / intertwining_condition E u + φ +
      4 * (mul_vec_mem_valuation_ring E u 1 3 * s2 * r2 - mul_vec_mem_valuation_ring E u 2 3 * s1 * r1) * (intertwining_condition E u)⁻¹ := by
    field_simp
    simp only [matrix_scalar, d1, d2, intertwining_condition, exists_integral_commutator_expansion]; ring
  have inst_normalized_inverse_data_linear : NondegenerateAdjointRepresentation E u θ η δ' = NondegenerateAdjointRepresentation E u θ η δ + 2 * gaussian_twist_jet E u * tendsto_inv_pow_at_top_zero * intertwining_condition E u - 4 * s1 * r1 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) +
      4 * s2 * r2 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) := by simp only [NondegenerateAdjointRepresentation, e0, d1, d2, intertwining_condition, exists_integral_commutator_expansion]; ring
  refine ⟨valuation_subring_le_of_center_le (r := mul_pow_add_sq_le - 2 * (mul_vec_mem_valuation_ring E u 1 3 * s2 * r2 - mul_vec_mem_valuation_ring E u 2 3 * s1 * r1) * (intertwining_condition E u)⁻¹ * mul_vec_mem_valuation_ring E u 1 3) (by vr)
    (by simp only [weighted_polynomial_submodule_of_lattice_pairs, d3 finite_prime_condition_of_max_valuation_diff, hypersurface_presentation_inr]; ring), valuation_subring_le_of_center_le (r := x ^ 3 * s0 * intertwining_condition E u * (tendsto_inv_pow_at_top_zero + add_le_mul_add_div * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) - mul_vec_mem_valuation_ring E u 2 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [distinguished_element, weighted_polynomial_submodule_of_lattice_pairs, d3 spe_100, hypersurface_presentation_inr, inst_normalized_inverse_data_linear]
    linear_combination 2 * x ^ 3 * intertwining_condition E u * (tendsto_inv_pow_at_top_zero + add_le_mul_add_div * 7⁻¹) * pair_eq_code_of_equality - 4 / 7 * x ^ 7 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 *
      (mul_vec_mem_valuation_ring E u 1 3 * s2 * r2 - mul_vec_mem_valuation_ring E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine valuation_subring_le_of_center_le (r := s0 * tendsto_inv_pow_at_top_zero * intertwining_condition E u - s1 * r1 *
      (1 ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) - mul_vec_mem_valuation_ring E u 2 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + mul_vec_mem_valuation_ring E u 1 3 - mul_vec_mem_valuation_ring E u 2 3) * (mul_vec_mem_valuation_ring E u 1 3 * s2 * r2 - mul_vec_mem_valuation_ring E u 2 3 * s1 * r1)) (by vr) ?_
    rw [inst_normalized_inverse_data_linear, ← pair_eq_code_of_equality]
    have : mul_vec_mem_valuation_ring E u 0 3 = gaussian_twist_jet E u + mul_vec_mem_valuation_ring E u 1 3 - mul_vec_mem_valuation_ring E u 2 3 := by rw [gaussian_twist_jet]; ring
    linear_combination 2 * tendsto_inv_pow_at_top_zero * intertwining_condition E u * pair_eq_code_of_equality + 4 / 7 * gaussian_twist_jet E u * (mul_vec_mem_valuation_ring E u 1 3 * s2 * r2 - mul_vec_mem_valuation_ring E u 2 3 * s1 * r1) * this
  · rw [show mutual_dependence_and_separation_1 E u δ' - mutual_dependence_and_separation_1 E u δ = 2 * (add_le_mul_add_div * mul_vec_mem_valuation_ring E u 1 3 - mul_vec_mem_valuation_ring E u 0 3 * mul_pow_add_sq_le) by simp only [mutual_dependence_and_separation_1, d3 spe_100, d3 finite_prime_condition_of_max_valuation_diff]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (valuation_subring_le_of_center_le (by assumption) rfl)))
end WittCoordinateLift
theorem WittCoordinateLift.adjoint_transform_sub_valuation_le [CharZero F] (h : WittCoordinateLift E u θ η w 1) (hz : w (1 ^ 7 * hypersurface_coefficient_family E u θ) ≤ w 8) (ap : WeightedFiberEstimate 2 w δ) (m : Fin 4) :
    w (NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) δ - NondegenerateAdjointRepresentation E u θ η δ) ≤ w 4 := by
  have function_subring_on : w (gaussian_twist_jet E u) ≤ w 2 := by simpa using h.function_subring_on
  have := h.inv_seven_mem_valuation_subring
  have distinguished_submodule : mul_vec_mem_valuation_ring E u 1 3 ∈ w.valuationSubring := h.determinant_equations_of_local_bounds.le
  have unit_subspace : mul_vec_mem_valuation_ring E u 2 3 ∈ w.valuationSubring := h.evr_100.le
  have valuation_index_type : intertwining_condition E u ∈ w.valuationSubring := (h.FreeGradedGenerators hz).le
  have valuation_matrix_structure : gaussian_twist_jet E u ∈ w.valuationSubring := function_subring_on.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) y - y * gaussian_twist_jet E u * mul_vec_mem_valuation_ring E u 0 3 / 7) ∈ w.valuationSubring →
      exists_integral_commutator_expansion E (gaussian_twist_jet E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * gaussian_twist_jet E u * (gaussian_twist_jet E u + mul_vec_mem_valuation_ring E u 1 3 - mul_vec_mem_valuation_ring E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [gaussian_twist_jet]; ring
  have n1 := n distinguished_submodule (h.scaled_corrections_mem_valuation_subring hz).1
  have power_growth_estimate_of_le_pow := n unit_subspace (h.scaled_corrections_mem_valuation_subring hz).2
  have bracket_quadratic_form_le := w.map_sub_le function_subring_on h.p2
  have definable_formula_exists_arrays := w.map_add_le bracket_quadratic_form_le h.p1
  have eva_104 := w.map_sub_le definable_formula_exists_arrays h.p2
  obtain ⟨r1, _, e1⟩ := exists_integral_sub_error ap function_subring_on h.p2
  obtain ⟨r2, _, e2⟩ := matrix_condition_transport ap bracket_quadratic_form_le h.p1
  obtain ⟨add_le_mul_add_div, _, spe_100⟩ := exists_integral_sub_error ap definable_formula_exists_arrays h.p2
  obtain ⟨mul_pow_add_sq_le, _, finite_prime_condition_of_max_valuation_diff⟩ := neg_error_mem_double ap function_subring_on
  obtain ⟨polynomial_comparison, _, integral_polynomial_hypothesis_of_aux_conditions⟩ := neg_error_mem_double ap h.p1
  obtain ⟨diff_integral_of_matrix_bounds, _, eval_zero_combination_eq_sq⟩ := neg_error_mem_double ap h.p2
  obtain ⟨differential_comparison, _, h_loc_14860⟩ := neg_error_mem_double ap bracket_quadratic_form_le
  obtain ⟨valuation_data_of_base, _, differential_control_of_integrality⟩ := neg_error_mem_double ap eva_104
  have exists_rational_intertwiner_of_weight_vanishing := h.exists_rational_intertwiner_of_weight_vanishing
  have exists_unique_adic_variable_lift : η 0 = η 1 + η 3 - η 2 := by linear_combination h.exists_unique_adic_variable_lift
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → gaussian_twist_jet E (derivation_bound_of_galois m u) = g → zero_free_polydisc_iff_ring_bifiltration E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) 1 3 = p →
      zero_free_polydisc_iff_ring_bifiltration E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) 2 3 = q → δ g * intertwining_condition E (derivation_bound_of_galois m u) - (derivation_bound_of_galois m η 1 - derivation_bound_of_galois m η 3 + δ p) * exists_integral_commutator_expansion E g (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 2 3) +
        (derivation_bound_of_galois m η 2 - derivation_bound_of_galois m η 3 + δ q) * exists_integral_commutator_expansion E g (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 1 3) - NondegenerateAdjointRepresentation E u θ η δ = 4 * r →
      w (NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) δ - NondegenerateAdjointRepresentation E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact valuation_subring_le_of_center_le hr e
  revert m
  refine exists_admissible_scale_index (by simp [derivation_bound_of_galois]) ?_ ?_ ?_
  · refine key 1 (-gaussian_twist_jet E u) (gaussian_twist_jet E u - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3 + zero_free_polydisc_iff_ring_bifiltration E u θ 1 3 - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3) (-zero_free_polydisc_iff_ring_bifiltration E u θ 2 3)
      (-(mul_pow_add_sq_le * (intertwining_condition E u + exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3))) - (r1 + r2 + add_le_mul_add_div) * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) -
        diff_integral_of_matrix_bounds * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - 2 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3))) (by vr)
      (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, mul_vec_mem_valuation_ring]; ring) (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; linear_combination -exists_rational_intertwiner_of_weight_vanishing) (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; ring) ?_
    rw [finite_prime_condition_of_max_valuation_diff, spe_100, e2, e1, eval_zero_combination_eq_sq, NondegenerateAdjointRepresentation, derivative_transformed_section, derivative_transformed_section]
    generalize δ (gaussian_twist_jet E u) = d0, δ (zero_free_polydisc_iff_ring_bifiltration E u θ 1 3) = d1, δ (zero_free_polydisc_iff_ring_bifiltration E u θ 2 3) = d2
    simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, intertwining_condition, exists_integral_commutator_expansion, gaussian_twist_jet, mul_vec_mem_valuation_ring, exists_unique_adic_variable_lift, map_sub, map_add, map_neg]; ring
  · refine key 2 (gaussian_twist_jet E u) (-zero_free_polydisc_iff_ring_bifiltration E u θ 1 3) (gaussian_twist_jet E u - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3)
      (polynomial_comparison * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) - r1 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3)) (by vr)
      (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, mul_vec_mem_valuation_ring]; ring) (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; ring) (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; linear_combination -exists_rational_intertwiner_of_weight_vanishing) ?_
    rw [integral_polynomial_hypothesis_of_aux_conditions, e1, NondegenerateAdjointRepresentation, derivative_transformed_section, derivative_transformed_section]
    generalize δ (gaussian_twist_jet E u) = d0, δ (zero_free_polydisc_iff_ring_bifiltration E u θ 1 3) = d1, δ (zero_free_polydisc_iff_ring_bifiltration E u θ 2 3) = d2
    simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, intertwining_condition, exists_integral_commutator_expansion, gaussian_twist_jet, mul_vec_mem_valuation_ring, exists_unique_adic_variable_lift, map_sub, map_add, map_neg]; ring
  · refine key 3 (-gaussian_twist_jet E u) (-(gaussian_twist_jet E u - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3 + zero_free_polydisc_iff_ring_bifiltration E u θ 1 3 - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3)) (-(gaussian_twist_jet E u - zero_free_polydisc_iff_ring_bifiltration E u θ 2 3))
      (mul_pow_add_sq_le * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) - exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - intertwining_condition E u) +
        (valuation_data_of_base - r1 - r2 - add_le_mul_add_div) * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3) +
        (differential_comparison - r1) * (exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 1 3) - 2 * exists_integral_commutator_expansion E (gaussian_twist_jet E u) (mul_vec_mem_valuation_ring E u 2 3))) (by vr)
      (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, mul_vec_mem_valuation_ring]; ring) (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; linear_combination exists_rational_intertwiner_of_weight_vanishing)
      (by simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, gaussian_twist_jet, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; linear_combination exists_rational_intertwiner_of_weight_vanishing) ?_
    rw [finite_prime_condition_of_max_valuation_diff, differential_control_of_integrality, h_loc_14860, spe_100, e2, e1, NondegenerateAdjointRepresentation, derivative_transformed_section, derivative_transformed_section]
    generalize δ (gaussian_twist_jet E u) = d0, δ (zero_free_polydisc_iff_ring_bifiltration E u θ 1 3) = d1, δ (zero_free_polydisc_iff_ring_bifiltration E u θ 2 3) = d2
    simp only [distance_configuration_condition.derivation_bound_of_galois, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, intertwining_condition, exists_integral_commutator_expansion, gaussian_twist_jet, mul_vec_mem_valuation_ring, exists_unique_adic_variable_lift, map_sub, map_add, map_neg]; ring

end w_arith.distance_configuration_condition

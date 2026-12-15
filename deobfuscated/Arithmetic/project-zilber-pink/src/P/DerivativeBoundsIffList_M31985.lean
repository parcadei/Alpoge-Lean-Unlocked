import P.IsIntegralOfPrimeLocalTests_M95580
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem exists_power_bound_of_coeff (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem derivative_bounds_iff_list {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : has_normalized_inverse_data (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [has_normalized_inverse_data, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : upper_half_plane_relation g ℤ) (x : power_series_order_ideal g × power_series_order_ideal g → R) (p : power_series_order_ideal g × power_series_order_ideal g) :
    ∑ k, ((is_term_add A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * weighted_degree_sequence_condition.G.bounded_doubled_coordinates x - weighted_degree_sequence_condition.G.bounded_doubled_coordinates x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← ad_apply_eq_commutator, ← show (is_term_add A).map (Int.cast : ℤ → R) = is_term_add (A.map (Int.cast : ℤ → R)) from map_relation_transform (Int.castRingHom R) A]; rfl
theorem weighted_sum_eq_matrix_trace {R : Type} [CommRing R] (A : upper_half_plane_relation g ℤ) (x : power_series_order_ideal g × power_series_order_ideal g → R) :
    ∑ k : power_series_order_ideal g × power_series_order_ideal g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * weighted_degree_sequence_condition.G.bounded_doubled_coordinates x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem period_commuting_matrix_relation (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {ε φ : upper_half_plane_relation g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * ε) (c2 : φ * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * φ) (hb : has_normalized_inverse_data b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (power_series_order_ideal g) + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, trace_symplectic_sandwich, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (symplectic_trace_nonpos_and_eq_zero l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (symplectic_trace_nonpos_and_eq_zero l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (symplectic_trace_nonpos_and_eq_zero l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (abs_trace_le_card_mul_1 (normalized_inverse_data_mul_2 (normalized_inverse_mul_symplectic_1 (normalized_inverse_transpose hb)) (normalized_inverse_mul_symplectic_1 hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem symplectic_idempotent_criterion (l1 : coefficientNorm_1) (exists_bounded_integral_solution : annihilator_continuity_condition_1) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : upper_half_plane_relation g ℚ), SiegelGeometry.SmallRangeSequence 𝔥 τ →
    finite_index_span_condition 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : upper_half_plane_relation g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      has_normalized_inverse_data ((N + 2) ^ c : ℕ) e ∧ exists_derivation_over_algebraic_extension e = (q : ℚ) • ε := by
  obtain ⟨c₁, exists_bounded_integral_solution⟩ := exists_bounded_integral_solution (power_series_order_ideal g × power_series_order_ideal g)
  set n := Fintype.card (power_series_order_ideal g)
  obtain ⟨c₂, h2⟩ := exists_power_bound_of_coeff (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff => ?_⟩
  let ι := {A : upper_half_plane_relation g ℤ // has_normalized_inverse_data N A ∧ exists_derivation_over_algebraic_extension A ∈ 𝔥} × (power_series_order_ideal g × power_series_order_ideal g)
  have cm : ∀ X : upper_half_plane_relation g ℚ, (∀ i : ι, (exists_derivation_over_algebraic_extension i.1.1 * X - X * exists_derivation_over_algebraic_extension i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, derivative_bounds_iff_list.2 b, a⟩, (i, j))) (sp hA))
  have relation_idempotent_presentation : ∀ X : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → arithmetic_analytic_parametrization_base_change ℝ X * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ X := fun X h =>
    sub_eq_zero.1 (bracket_span_le (U := ⊥) (fun A hA => by
      change arithmetic_analytic_parametrization_base_change ℝ X * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * arithmetic_analytic_parametrization_base_change ℝ X = 0
      rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, h A hA, sub_self]) _ ad.2.2)
  have evr_100 : ∀ (i : ι) k, |is_term_add i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    derivative_bounds_iff_list.1 (by push_cast; exact normalized_inverse_double i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have projection_eq_of_bracket_eq_zero : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have transpose_mul_form_eq_form_mul : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have closed_pair_orbit_bound : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : upper_half_plane_relation g ℤ // has_normalized_inverse_data P φ ∧ ∀ A ∈ 𝔥, A * exists_derivation_over_algebraic_extension φ = exists_derivation_over_algebraic_extension φ * A}
  have decode_assignment : arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ ε = arithmetic_analytic_parametrization_base_change ℝ ε := by rw [← matrix_condition_base_change_mul, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * arithmetic_analytic_parametrization_base_change ℝ ε).trace := fun φ =>
    IntegralMatrixLattices.exists_integer_trace_1 φ.1 (arithmetic_analytic_parametrization_base_change ℝ ε) (exists_derivation_over_algebraic_extension φ.1 * ε).trace (by
      rw [← to_real_of_int]; change _ * (arithmetic_analytic_parametrization_base_change ℝ _ * _) = arithmetic_analytic_parametrization_base_change ℝ _ * _
      rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, ← mul_assoc, ← finite_prime_condition_of_max_valuation_diff _ φ.2.2, mul_assoc, e1]) (by rw [← trace_matrix_base_change, matrix_condition_base_change_mul, ← to_real_of_int]; rfl)
  choose y hy using ex
  obtain ⟨q, z, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := (exists_bounded_integral_solution (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => is_term_add i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (evr_100 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (derivative_bounds_iff_list.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := period_commuting_matrix_relation l1 ad.1 decode_assignment (by rw [← base_change_symplectic_form, ← matrix_condition_base_change_mul, ← e2, matrix_condition_base_change_mul]; rfl) (relation_idempotent_presentation ε spe_100)
          (to_real_of_int φ.1 ▸ relation_idempotent_presentation _ φ.2.2) (normalized_inverse_cast_iff.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨valuation_nat_eq_one_of_comap_eq (arithmetic_analytic_parametrization_base_change ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← to_real_of_int]; change (arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension i.1.1) * arithmetic_analytic_parametrization_base_change ℝ ε - arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension i.1.1)) _ _ = _
        rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, spe_100 _ i.1.2.2]; simp
      · exact (weighted_sum_eq_matrix_trace φ.1 _).trans (hy φ).symm⟩
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ z : power_series_order_ideal g × power_series_order_ideal g → ℤ, (∀ i : ι, ∑ k, is_term_add i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) = exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left transpose_mul_form_eq_form_mul _
  refine ⟨q, weighted_degree_sequence_condition.G.bounded_doubled_coordinates z, bracket_quadratic_form_le, definable_formula_exists_arrays.trans le, derivative_bounds_iff_list.2 fun i j => (eva_104 (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε) = (exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, spe_100 A hA, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z (fun i => by simpa using definable_exists_finite_coefficient_data (.inl i)) A hA]
  have d2 : ∀ φ : ι', (exists_derivation_over_algebraic_extension φ.1 * (exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have shifted_commutator_sandwich_eq_zero : (exists_derivation_over_algebraic_extension φ.1 * exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z)).trace = q * y φ :=
      (weighted_sum_eq_matrix_trace φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast definable_exists_finite_coefficient_data (.inr φ))
    have mul_106 : (exists_derivation_over_algebraic_extension φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_matrix_base_change, matrix_condition_base_change_mul, Rat.cast_intCast, hy, ← to_real_of_int]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, shifted_commutator_sandwich_eq_zero, mul_106, smul_eq_mul, sub_self]
  generalize exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε = δ at *
  let f : (power_series_order_ideal g × power_series_order_ideal g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨weighted_degree_sequence_condition.G.bounded_doubled_coordinates, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, tez_100, twm_100, rfl⟩
        exact d2 ⟨weighted_degree_sequence_condition.G.bounded_doubled_coordinates w, derivative_bounds_iff_list.2 fun i j => (tez_100 (i, j)).trans (by exact_mod_cast p2), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w twm_100⟩)
    ((exists_bounded_integral_solution ι (2 * N) (fun i => is_term_add i.1.1 i.2) 0 fun i => ⟨by simp, evr_100 i⟩).1 (valuation_nat_eq_one_of_comap_eq (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have blo_104 := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold PlaceSpecialization at s
      change (exists_derivation_over_algebraic_extension i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * exists_derivation_over_algebraic_extension i.1.1) _ _ = 0
      generalize exists_derivation_over_algebraic_extension i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + blo_104 * A * j * δᵀ * j
          + j * Aᵀ * blo_104 * δᵀ * j]
      rfl)
  refine matrix_base_change_injective (K := ℝ) (((symplectic_trace_nonpos_and_eq_zero l1 ad.1 (relation_idempotent_presentation δ d1)).2 ?_).trans matrix_base_change_zero.symm)
  have := trace_matrix_base_change (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrix_condition_base_change_mul, matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end is_admissible_matrix.galois_equivariant_correspondence_growth.G

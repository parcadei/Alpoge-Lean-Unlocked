import P.DropNonposOfZeroDirection_M64389
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem degree_bound_of_polynomial_identity (pu : valued_intermediate_field_condition_1) (o : valuation_neighborhood_condition r y u₀ O) (h : complex_neighborhood_condition r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (one_analytic_and_order_zero r y).1 a (one_analytic_and_order_zero r y).2).2 hq
theorem valuation_apply_lt_one (pu : valued_intermediate_field_condition_1) (o : valuation_neighborhood_condition r y u₀ O) (h : complex_neighborhood_condition r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := exists_ne_limit_on_imaginary_axis a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (one_analytic_and_order_zero r y).1 h (one_analytic_and_order_zero r y).2 a).not.2 hq.not_ge
theorem abs_val_eq_one_of_valuation_eq_one {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem ex_reciprocal_pow_eq_one (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← number_field_prime_condition_16.ex_zpow]
  refine Eq.trans (congrArg ex ?_) (number_field_prime_condition_16.quadratic_exp_invariant_int_shift 1)
  push_cast; field_simp
theorem matrix_reduction_mul_inv (N : ℕ) (γ : GermExpressionBound g) : number_field_prime_condition_16.lie_representation_of_adjoint_generation N γ.1 * number_field_prime_condition_16.lie_representation_of_adjoint_generation N (γ⁻¹).1 = 1 ∧ number_field_prime_condition_16.lie_representation_of_adjoint_generation N (γ⁻¹).1 * number_field_prime_condition_16.lie_representation_of_adjoint_generation N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem congruent_one_inv {N : ℕ} {γ : GermExpressionBound g} (h : congruent_at_prime N γ.1 1) : congruent_at_prime N (γ⁻¹).1 1 := number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (by
  have := (matrix_reduction_mul_inv N γ).1
  rwa [number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 h, map_one, one_mul, ← map_one (number_field_prime_condition_16.lie_representation_of_adjoint_generation N)] at this)
theorem sub_is_relative_derivation_iff {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    Isr_100 l (A - B) ↔ number_field_prime_condition_16.lie_representation_of_adjoint_generation l A = number_field_prime_condition_16.lie_representation_of_adjoint_generation l B := number_field_prime_condition_16.conjugate_period_lattice_iff_local
theorem germ_lie_representation {l : ℕ} {a b : GermExpressionBound g} (h : congruent_at_prime l a.1 b.1 ∨ congruent_at_prime l a.1 (-b.1)) : number_field_prime_condition_16.lie_representation_of_adjoint_generation l (germ_derivation_polynomial a) = number_field_prime_condition_16.lie_representation_of_adjoint_generation l (germ_derivation_polynomial b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ number_field_prime_condition_16.lie_representation_of_adjoint_generation l a.1 = ε • number_field_prime_condition_16.lie_representation_of_adjoint_generation l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 h⟩
    · exact ⟨-1, by simp, by rw [number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 h]; simp⟩
  have spe_100 : number_field_prime_condition_16.lie_representation_of_adjoint_generation l (b⁻¹).1 = ε • number_field_prime_condition_16.lie_representation_of_adjoint_generation l (a⁻¹).1 := by
    rw [← mul_one (number_field_prime_condition_16.lie_representation_of_adjoint_generation l (b⁻¹).1), ← (matrix_reduction_mul_inv l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (matrix_reduction_mul_inv l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun spe_100 q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, number_field_prime_condition_16.integer_representation_apply] at a1 a2
  simp only [number_field_prime_condition_16.integer_representation_apply, germ_derivation_polynomial, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem commutator_is_relative_derivation {l : ℕ} (hl : l.Prime) {A N : upper_half_plane_relation g ℤ} {s b : ℤ} {v : HomogeneousDerivationPolynomial g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : Isr_100 l (s • A - b • N)) (h' : Isr_100 l (is_term_add N * v - v * is_term_add N)) : Isr_100 l (is_term_add A * v - v * is_term_add A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [sub_is_relative_derivation_iff, number_field_prime_condition_16.lie_representation_zsmul, number_field_prime_condition_16.lie_representation_zsmul] at h
  have e : (s : ZMod l) • number_field_prime_condition_16.lie_representation_of_adjoint_generation l (is_term_add A) = (b : ZMod l) • number_field_prime_condition_16.lie_representation_of_adjoint_generation l (is_term_add N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, number_field_prime_condition_16.integer_representation_apply, is_term_add, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : upper_half_plane_relation g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : upper_half_plane_relation g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [sub_is_relative_derivation_iff, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem conjugate_square_zero_specialization (γ R : GermExpressionBound g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : PlaceSpecialization (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ PlaceSpecialization ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have evr_100 : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have blm_100 : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose evr_100
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, evr_100, ← mul_assoc (J _ _), ← mul_assoc (J _ _), blm_100]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem matrix_mul_action_eq_comp_apply (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  rw [(exists_square_decomposition_of_quartic g).1, (exists_square_decomposition_of_quartic g).1, (exists_square_decomposition_of_quartic g).1, Submonoid.coe_mul, number_field_prime_condition_16.germ_value_mul,
    (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ).1).2 τ h).2.2 _ ((exists_square_decomposition_of_quartic g).2.1 δ).1]
theorem doubled_coordinates_bound (hA : complex_tuple_arithmetic_condition) (lv : Ari_100 g M) (hM : 0 < M) (c₀ : FiniteRelationWitnesses g M) {γ : GermExpressionBound g} (h : γ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → ∀ a,
      bounded_doubled_coordinates l c₀ (arithmeticAction_1 γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * bounded_doubled_coordinates l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, ex_reciprocal_pow_eq_one hM, one_pow, one_mul]
theorem bounded_coordinates_of_unit_valuation (homogeneous_relation_of_graded_vanishing : theta_congruence_up_to_sign) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g)
    {c₀ : FiniteRelationWitnesses g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (bounded_doubled_coordinates l c₀ τ a) ≤ 1)
    {T : Finset (FiniteRelationWitnesses g M)} (hT : finite_witness_condition T) (one : ∀ c ∈ T, O.valuation (tangent_minor_cross_identity M c₀ τ c) = 1) {U : IntegralLieBracketBasis g → ℂ} {ω : ℂ}
    (h_loc_8528 : O.valuation ω = 1) {a b : GermExpressionBound g} (pa : theta_conjugation_relation 32 a.1) (pb : theta_conjugation_relation 32 b.1) (bounded_relation_complexity_of_section_coordinate : Bou_100 ω U (bounded_doubled_coordinates l c₀ τ) O a.1)
    (norm_leading_coeff_mul_le : Bou_100 ω U (bounded_doubled_coordinates l c₀ τ) O b.1) : number_field_prime_condition_16.lie_representation_of_adjoint_generation l (germ_derivation_polynomial a) = number_field_prime_condition_16.lie_representation_of_adjoint_generation l (germ_derivation_polynomial b) := by
  obtain ⟨k, bounded_relation_complexity_of_section_coordinate⟩ := bounded_relation_complexity_of_section_coordinate
  obtain ⟨k', norm_leading_coeff_mul_le⟩ := norm_leading_coeff_mul_le
  have map_partial_sum : ∀ x, (number_field_evaluation_estimate M τ c₀)⁻¹ * theta_coefficient_1 (2 * l) τ x = bounded_doubled_coordinates l c₀ τ x := fun x => by rw [bounded_doubled_coordinates, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at h_loc_8528
  have F := homogeneous_relation_of_graded_vanishing g l hl ho τ hτ (number_field_evaluation_estimate M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, h_loc_8528]; simp)
    (fun c => by
      simp only [map_partial_sum]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        doubled_coordinates_eq_tangent_minor hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (norm_leading_coeff_mul_le x) (bounded_relation_complexity_of_section_coordinate x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, h_loc_8528, one_pow,
        one_mul] at this
      rwa [map_partial_sum, map_partial_sum]
  exact germ_lie_representation (F.imp (fun h => number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd h (Dvd.intro_left _ rfl))
    fun h => number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd h (Dvd.intro_left _ rfl))
theorem tendsto_doubled_coordinates (analytic_of_finite_condition : valuative_descent_condition) {β : ℂ → invariant_forms_submodule g} {b : invariant_forms_submodule g} (h : TwoPointTestFunction β b) {c₀ : FiniteRelationWitnesses g M} (h0 : number_field_evaluation_estimate M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : IntegralLieBracketBasis g) : Tendsto (fun t : ℝ => bounded_doubled_coordinates l c₀ (sym (β (t * I))) a) atTop (𝓝 (bounded_doubled_coordinates l c₀ (sym b) a)) :=
  (rational_intertwiner_of_descent analytic_of_finite_condition h _).div (rational_intertwiner_of_descent analytic_of_finite_condition h _) h0

theorem prime_field_condition_of_nondegenerate (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (analytic_of_finite_condition : valuative_descent_condition) (pu : valued_intermediate_field_condition_1) (exists_integral_commutator_expansion : valuation_extension_neighborhood_principle) (hA : complex_tuple_arithmetic_condition) (homogeneous_relation_of_graded_vanishing : theta_congruence_up_to_sign) (det_is_unit_1 : intermediate_valuation_condition_50) : intermediate_valuation_hypothesis_4 := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl h_loc_3483 he eve_101 u1 mem_subfield_of_algebraic_sequence hκ
  obtain ⟨A1, A2⟩ := exists_integral_commutator_expansion g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨h_lt_382, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ matrix_point_compatibility, EtaleSolution I c₀ (affine_height_le_of_pullback_vanishes (β u)) (homogeneous_quotient_span_eq_iff (β u)) (β u).2 := fun u hu => (C.homogeneous_system_of_integral_extension _ (B.2 u hu)).1
  have h_loc_7896 : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.homogeneous_system_of_integral_extension _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ realization_map_val φ hξ ty
  have h_loc_5973 : ∀ k : ℕ, complex_neighborhood_condition r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    complex_neighborhood_pow (complex_neighborhood_congr (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, ist_101⟩ := doubled_coordinates_bound hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, ite_101⟩ := doubled_coordinates_bound hA lv hM c₀ (C.st true γ) hl.pos
  have dedekind_valuation_condition_1 : ∀ a, complex_neighborhood_condition r y fun u => bounded_doubled_coordinates l c₀ (arithmeticAction_1 (ρ false γ).1 (affine_height_le_of_pullback_vanishes (β u))) a := fun a =>
    complex_neighborhood_congr (complex_neighborhood_mul (h_loc_5973 k₁) (A2 _).1) fun u hu => (ist_101 _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have matrix_inv_and_det_derivative_formulas : ∀ a, complex_neighborhood_condition r y fun u => bounded_doubled_coordinates l c₀ (arithmeticAction_1 (ρ true γ).1 (homogeneous_quotient_span_eq_iff (β u))) a := fun a =>
    complex_neighborhood_congr (complex_neighborhood_mul (h_loc_5973 k₂) (A2 _).2) fun u hu => (ite_101 _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, derivation_coordinate_eq_sum⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, deriv_eq_sub_base_value⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := C.modular_action_equivariance γ _ (B.2 _ o.1)
  rw [show affine_height_le_of_pullback_vanishes (exists_rational_matrix_polynomials γ.1 (β u₀)) = _ from bracket_quadratic_form_le, show homogeneous_quotient_span_eq_iff (exists_rational_matrix_polynomials γ.1 (β u₀)) = _ from definable_formula_exists_arrays, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -, closed_pair_orbit_bound⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_mem_1338, h_le_5430, b, exi_122, evr_100, blm_100⟩ := hκ rfl
    obtain ⟨-, k, tensor_valuation_bound⟩ := hA g M lv c₀ κ h_mem_1338 (number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd h_le_5430 ⟨8, rfl⟩)
    obtain ⟨coordinate_ratio_bound, -, h_loc_22924⟩ := tensor_valuation_bound _ evr_100.1 exi_122
    have exists_subst_hom_preserving_constant : sym (act_on_analytic_coordinates κ b) = arithmeticAction_1 κ.1 (sym b) := sym_of_symmetric (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic κ evr_100.1).1.1
    have h_loc_18768 : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h_lt_382
    have pm : theta_conjugation_relation 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 (number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd g2 h_loc_18768), number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 h_le_5430,
        number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 (congruent_one_inv (number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd g1 h_loc_18768))]; simp))
    have h_loc_8528 : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := ArithmeticMatrixTheory.valuation_root_of_unity_2 _ (by positivity) (ex_reciprocal_pow_eq_one hM)
    have rel : ∀ x, O.valuation (bounded_doubled_coordinates l c₀ (arithmeticAction_1 (ρ false γ).1 (affine_height_le_of_pullback_vanishes (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        bounded_doubled_coordinates l c₀ (arithmeticAction_1 (ρ true γ).1 (homogeneous_quotient_span_eq_iff (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [ist_101 _ p1 projection_eq_of_bracket_eq_zero, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((deriv_eq_sub_base_value _ p2 transpose_mul_form_eq_form_mul).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_loc_8528, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (tendsto_doubled_coordinates analytic_of_finite_condition evr_100 exi_122 l a).sub
        ((tendsto_doubled_coordinates analytic_of_finite_condition blm_100 (by rw [exists_subst_hom_preserving_constant]; exact coordinate_ratio_bound) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [exists_subst_hom_preserving_constant, ← (h_loc_22924 l hl.pos).1 a, sub_self] at t0
      have := valuation_apply_lt_one pu o (complex_neighborhood_sub (A2 a).1 (complex_neighborhood_mul (h_loc_5973 k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', weighted_assignment_term, exists_monic_division_degree_bound⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := degree_bound_of_polynomial_identity pu o (A1 i); exact this
    have h_loc_3173 : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := bounded_coordinates_of_unit_valuation homogeneous_relation_of_graded_vanishing hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM h_lt_382; omega))
      (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic (ρ true γ) p2).1
      (abs_val_eq_one_of_valuation_eq_one (by have := degree_bound_of_polynomial_identity pu o (complex_neighborhood_rat_constant (2 * l)); push_cast at this; exact this)
        (by have := degree_bound_of_polynomial_identity pu o (complex_neighborhood_rat_constant (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ h_loc_3173))
      (fun a => by have := degree_bound_of_polynomial_identity pu o (matrix_inv_and_det_derivative_formulas a); exact this) h_loc_7896.1 (fun c' hc' => by
        have := h_loc_7896.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(deriv_eq_sub_base_value _ p2 transpose_mul_form_eq_form_mul).2.1, ← (closed_pair_orbit_bound c').2]
        refine abs_val_eq_one_of_valuation_eq_one (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) h_loc_8528 pm pm' ⟨_, rel⟩ weighted_assignment_term
    refine sub_is_relative_derivation_iff.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact sub_is_relative_derivation_iff.1 exists_monic_division_degree_bound
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, padic_value_prime_zpow, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have projection_relations_vanish : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := conjugate_square_zero_specialization (ρ false γ) _ u1 mem_subfield_of_algebraic_sequence
    rw [← projection_relations_vanish] at c1 c2
    obtain ⟨b, hb⟩ := det_is_unit_1 g M lv c₀ (fun u => arithmeticAction_1 (ρ false γ).1 (affine_height_le_of_pullback_vanishes (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl h_loc_3483 he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic _ (pt u hu).1).1, (derivation_coordinate_eq_sum _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [eve_101 u hu, show affine_height_le_of_pullback_vanishes (exists_rational_matrix_polynomials R.1 (β u)) = _ from (C.modular_action_equivariance R _ (B.2 u hu)).1, ← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ (pt u hu).1,
          ← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ (pt u hu).1, projection_relations_vanish, inv_mul_cancel_right], by rw [eve_101 u hu]; rfl⟩) az padic_value_prime_zpow.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, matrix_relation_of_mem⟩ := pu _ r y _ (dedekind_valuation_condition_1 ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, matrix_relation_of_mem, le_antisymm
          ((o.2.2 _ _ _ _ (complex_neighborhood_pow (A1 _) k) (complex_neighborhood_pow (dedekind_valuation_condition_1 _) D) (rational_growth_pow az k) (rational_growth_pow matrix_relation_of_mem D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (complex_neighborhood_pow (dedekind_valuation_condition_1 _) D) (complex_neighborhood_pow (A1 _) k) (rational_growth_pow matrix_relation_of_mem D) (rational_growth_pow az k)).1 sl.le), qc⟩
    exact commutator_is_relative_derivation hl hs hb padic_value_prime_zpow.2

end SiegelGeometry.weighted_degree_sequence_condition.R

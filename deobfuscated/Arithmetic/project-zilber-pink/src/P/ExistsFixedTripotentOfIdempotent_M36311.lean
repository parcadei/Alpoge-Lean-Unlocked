import P.ExistsIntegralAdjointSeparator_M70851
import P.MemOfCoordinateExtension_M95504
import P.MemOfCoordinateExtension_M83225
import P.NumberFieldCoordinateConditions_M98241

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.N
open Matrix Complex finite_scale_index finite_scale_index.fib_100.coordinate_neighborhood
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toC)
open SiegelGeometry.Count_1.is_dependent_over_set (block_sum_equiv block_sum_mul_eq_zero block_sum_eq_upper_right exists_bounded_inverse_1)
variable {g : ℕ}

structure NilpotentPeriodMap (D : IsHypersurfacePresentation) (π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ) (n : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition D.n ℂ) : Prop where
  mem : ∀ τ ∈ exi_130 g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, D.PeriodUniformization (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : WittCoordinateLift g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  norm_sq_mul_pow_le_sum_of_squares : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, SiegelGeometry.Med_100 c τ → ‖n τ + (2 * I) • block_mem_lie_algebra_iff (π τ)‖ ≤ C
  inj : ∀ τ ∈ exi_130 g, ∀ S : WittCoordinateLift g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem directional_quadratic_estimate_1 {c : ℝ} (hc : 0 < c) {τ : WittCoordinateLift g} (h : SiegelGeometry.Med_100 c τ) : SiegelGeometry.Count_1.wit_100 (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def exists_nonzero_twisted_power_sum : Matrix (Fin g) (Fin g) ℝ →+* WittCoordinateLift g := ofRealHom.mapMatrix
theorem matrix_eq_real_add_imag (τ : WittCoordinateLift g) : τ = exists_nonzero_twisted_power_sum (τ.map re) + I • exists_nonzero_twisted_power_sum (τ.map im) ∧ toC (complex_of_rooted_direction_system τ) = fromBlocks (exists_nonzero_twisted_power_sum (τ.map re) * exists_nonzero_twisted_power_sum (τ.map im)⁻¹)
    (-(exists_nonzero_twisted_power_sum (τ.map im) + exists_nonzero_twisted_power_sum (τ.map re) * exists_nonzero_twisted_power_sum (τ.map im)⁻¹ * exists_nonzero_twisted_power_sum (τ.map re))) (exists_nonzero_twisted_power_sum (τ.map im)⁻¹) (-(exists_nonzero_twisted_power_sum (τ.map im)⁻¹ * exists_nonzero_twisted_power_sum (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [exists_nonzero_twisted_power_sum, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem symplectic_period_identities {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : toC (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ ∧ derivation_to_triples τ * toC (complex_of_rooted_direction_system τ) = -I • derivation_to_triples τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg exists_nonzero_twisted_power_sum (mul_nonsing_inv _ u)
  have b := congrArg exists_nonzero_twisted_power_sum (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := matrix_eq_real_add_imag τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize exists_nonzero_twisted_power_sum (τ.map re) = X, exists_nonzero_twisted_power_sum (τ.map im) = Y, exists_nonzero_twisted_power_sum (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : WittCoordinateLift g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [derivation_to_triples, stacked_period_matrix, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem first_block_mul_period_eq_one (τ : WittCoordinateLift g) : stacked_period_matrix τ * fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) + fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) * derivation_to_triples τ = 1 := by
  rw [derivation_to_triples, stacked_period_matrix, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem period_block_identities (τ S : WittCoordinateLift g) : block_sum_equiv S * stacked_period_matrix τ = stacked_period_matrix (τ + S) - stacked_period_matrix τ ∧ derivation_to_triples τ * block_sum_equiv S = derivation_to_triples (τ - S) - derivation_to_triples τ ∧ derivation_to_triples τ * block_sum_equiv S * stacked_period_matrix τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [block_sum_eq_upper_right, stacked_period_matrix, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [stacked_period_matrix]
  · rw [block_sum_eq_upper_right, derivation_to_triples, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [derivation_to_triples]
  · simp [block_sum_eq_upper_right, derivation_to_triples, stacked_period_matrix, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem upper_block_condition_of_symmetric {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : SiegelGeometry.PlaceSpecialization (fromBlocks 0 S 0 0) := by
  simp [SiegelGeometry.PlaceSpecialization, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def projection_inverse_identities (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : upper_half_plane_relation g ℂ :=
  fromBlocks (I • (exists_nonzero_twisted_power_sum p.1 * exists_nonzero_twisted_power_sum p.2)) (exists_nonzero_twisted_power_sum p.1 - I • (exists_nonzero_twisted_power_sum p.1 * exists_nonzero_twisted_power_sum p.2 * exists_nonzero_twisted_power_sum p.1)) (I • exists_nonzero_twisted_power_sum p.2) (-I • (exists_nonzero_twisted_power_sum p.2 * exists_nonzero_twisted_power_sum p.1))
theorem continuous_projection_inverse : Continuous (projection_inverse_identities (g := g)) := by
  have r : Continuous (exists_nonzero_twisted_power_sum (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold projection_inverse_identities
  fun_prop

theorem exists_fixed_tripotent_of_idempotent {D : IsHypersurfacePresentation} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ} (s : fib_100.hypersurface_coordinate_condition D ρ π) : ∃ n, NilpotentPeriodMap D π n := by
  obtain ⟨b, -, h⟩ := exists_differential_span_certificate_1 s
  have j := h.common_multiple_map_injective (R := ℂ)
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (commute_or_bounded_common_multiple ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition D.n ℂ) (E : WittCoordinateLift g →ₗ[ℂ] upper_half_plane_relation g ℂ), (∀ S, commute_or_bounded_common_multiple ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : WittCoordinateLift g, S.IsSymm → E S = block_sum_equiv S := by
    let σ : WittCoordinateLift g →ₗ[ℂ] WittCoordinateLift g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ block_sum_equiv ∘ₗ σ, block_sum_equiv ∘ₗ σ, fun S => ?_, fun _ _ => block_sum_mul_eq_zero _ _, fun S u => congrArg block_sum_equiv ?_⟩
    · obtain ⟨x, e⟩ := h.exists_specialization_preimage (A := block_sum_equiv (σ S)) (upper_block_condition_of_symmetric (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change commute_or_bounded_common_multiple ℂ b (l (block_sum_equiv (σ S))) = block_sum_equiv (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have spe_100 : ∀ S S' (A : upper_half_plane_relation g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have finite_prime_condition_of_max_valuation_diff : ∀ S x, commute_or_bounded_common_multiple ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * commute_or_bounded_common_multiple ℂ b x * (1 - E S) := fun S x => by
    simp only [finite_family_element.quadratic_exp_mul_vec, map_add, map_smul, h.exists_integral_commutator_expansion, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, spe_100, mul_one, one_mul,
      mul_zero]
    module
  have integral_polynomial_hypothesis_of_aux_conditions : ∀ τ ∈ exi_130 g, commute_or_bounded_common_multiple ℂ b (block_mem_lie_algebra_iff (π τ)) = (2 : ℂ)⁻¹ • toC (complex_of_rooted_direction_system τ) := fun τ t => by
    rw [h.complex_of_rooted_direction_system τ t, show block_mem_lie_algebra_iff (π τ) = ofRealHom ∘ π τ from rfl, ← map_common_multiple]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => exists_complex_absolute_value fun x => j ?_, fun S S' => exists_complex_absolute_value fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.AnalyticDerivatives.projection_fixes_eigenvector (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.exists_integral_commutator_expansion, e0, mul_sub, sub_mul, mul_assoc, e1, spe_100, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, finite_prime_condition_of_max_valuation_diff, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, spe_100, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := symplectic_period_identities t
    obtain ⟨evr_100, blm_100⟩ := symplectic_period_identities t'
    have c1 : (1 - block_sum_equiv (τ' - τ)) * stacked_period_matrix τ' = stacked_period_matrix τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (period_block_identities _ _).1]; simp
    have c2 : (1 + block_sum_equiv (τ' - τ)) * stacked_period_matrix τ = stacked_period_matrix τ' := by rw [Matrix.add_mul, (period_block_identities _ _).1]; simp
    have curve_point_vanishing_of_fiber_hypotheses : derivation_to_triples τ' * (1 + block_sum_equiv (τ' - τ)) = derivation_to_triples τ := by rw [Matrix.mul_add, (period_block_identities _ _).2.1]; simp
    have integer_ring_criterion_of_saturation : derivation_to_triples τ * (1 - block_sum_equiv (τ' - τ)) = derivation_to_triples τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (period_block_identities _ _).2.1]; simp
    rw [IsHypersurfacePresentation.complex_structure_intertwine, h.exists_integral_commutator_expansion, map_smul, map_sub, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions τ t, integral_polynomial_hypothesis_of_aux_conditions τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (complex_of_rooted_direction_system τ') - (1 + block_sum_equiv (τ' - τ)) * toC (complex_of_rooted_direction_system τ) * (1 - block_sum_equiv (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * stacked_period_matrix τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, evr_100, sub_self]
    have d2 : derivation_to_triples τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, curve_point_vanishing_of_fiber_hypotheses, a2, Matrix.smul_mul, integer_ring_criterion_of_saturation, blm_100, sub_self]
    have d3 : toC (complex_of_rooted_direction_system τ') * V = I • V := by
      rw [← one_mul V, ← first_block_mul_period_eq_one τ', add_mul, Matrix.mul_assoc _ (derivation_to_triples τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), evr_100, Matrix.smul_mul]
    have analytic_complexity_bound : V * toC (complex_of_rooted_direction_system τ') = -I • V := by
      rw [← mul_one V, ← first_block_mul_period_eq_one τ', mul_add, ← Matrix.mul_assoc V (stacked_period_matrix τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (derivation_to_triples τ'), blm_100, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, analytic_complexity_bound]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.lie_bracket_intertwining _ (upper_block_condition_of_symmetric (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← map_common_multiple, e]
    ext (p | p) (q | q) <;> simp [block_sum_eq_upper_right, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ projection_inverse_identities) (l.continuous_of_finiteDimensional.comp continuous_projection_inverse).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le⟩ := exists_bounded_inverse_1 (τ.map im) _ (mul_pos hc hc) (directional_quadratic_estimate_1 hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => unit_equation_ratio_height_le p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, integral_polynomial_hypothesis_of_aux_conditions _ t.1, (matrix_eq_real_add_imag τ).2, inv_eq_right_inv map_zeta_ratio_inv_action, block_sum_eq_upper_right, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (projection_inverse_identities (τ.map re, Z))
    rw [projection_inverse_identities]
    congr 2
    · conv_lhs => lhs; rw [(matrix_eq_real_add_imag τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := symplectic_period_identities t
    have f : ∀ x, derivation_to_triples τ * commute_or_bounded_common_multiple ℂ b (D.complex_structure_intertwine (π τ) *ᵥ x) * stacked_period_matrix τ = -I • (derivation_to_triples τ * commute_or_bounded_common_multiple ℂ b x * stacked_period_matrix τ) := fun x => by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, h.exists_integral_commutator_expansion, integral_polynomial_hypothesis_of_aux_conditions τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => derivation_to_triples τ * commute_or_bounded_common_multiple ℂ b x * stacked_period_matrix τ) k
    simp only [IsHypersurfacePresentation.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (period_block_identities τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end ArithmeticMatrix.N

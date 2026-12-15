import P.ScaledBallMeanLeIntegral_M53216
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : complex_coordinate_condition n K} {r : ℝ}
end
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : PadicComplexValuation l}
theorem prime_bound_of_matrix_condition [PolynomialMethods.T.Sc] (parabolic_conjugation_integrality : T.exists_adjoint_weight_projector) (hE : intermediate_field_matrix_condition_4) : finite_scale_index.finitary_prime_condition.T.subfield_generation_condition_2 := by
  intro c c₁
  obtain ⟨N, hN⟩ := parabolic_conjugation_integrality c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, component_mul_projection_apply, -, -, num, transcendence_basis_specialization_step⟩ := κ.on l m
  rw [component_mul_projection_apply]
  generalize κ.d l m = d at transcendence_basis_specialization_step
  have hε := s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : OrthogonalParitySystem κ.b (τ.v l) d.e₁ := ⟨transcendence_basis_specialization_step.on.1, fun σ n => (transcendence_basis_specialization_step.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have tendsto_inv_pow_at_top_zero := (τ.pl l m).2.2.2.1
  have ok : AffineRelationSystem κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← map_scaled_filtration (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : bounded_analytic_chart_of_prime (τ.v l) k ∈ local_matrix_subgroup τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 k₁ ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], CyclotomicBaseField κ.D₁.L (exists_homogeneous_polynomial_over_algebra l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have ist_101 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 k₁ := a1 ▸ separating_level_coordinates_ext κ.b one_pos.le (level_bounds_and_inverse.1 hk).2.1.1
    refine ⟨⟨ist_101, by rw [a1, extend_sub_one]; exact separating_level_coordinates_ext κ.b (abs_nonneg _) (level_bounds_and_inverse.1 hk).2.1.2⟩, fun h mul_height_le_exp_of_log_height => ?_⟩
    have z : IntegralMatrixRealization κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 mul_height_le_exp_of_log_height with rfl | rfl
      exacts [d.ty.1.conjugate_matrix_action_bound.1, d.ty.2]
    refine padic_lie_coordinate_comparison κ.b hε a2 ist_101 (h₀ := τ.h) (fun σ => ?_) (inverse_level_compatibility.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((integral_realization_comp_iff _).2 z)
      (valuation_iff_arithmetic_family.2 (d.norm_sq_mul_pow_le_sum_of_squares.1 h (by rcases List.mem_pair.1 mul_height_le_exp_of_log_height with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 mul_height_le_exp_of_log_height with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, transcendence_basis_specialization_step.on.2.2.1 ▸ b⟩
      · by_cases n : power_series_evaluation_condition (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← aeval_preserves_congruence, d.cut.2.2.2.2, torsion_valuation_of_unit_order, mulVec_zero])
        · exact (transcendence_basis_specialization_step.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos tendsto_inv_pow_at_top_zero, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) tendsto_inv_pow_at_top_zero.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have prime_bound_of_valuation_reduction : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := H k hk p0 k₁.1 (by rw [prime_bound_of_valuation_reduction])
  obtain ⟨tez_100, twm_100⟩ := H k⁻¹ (inv_mem hk) (map_inv (bounded_analytic_chart_of_prime (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [prime_bound_of_valuation_reduction]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← prime_bound_of_valuation_reduction] at a2
  obtain ⟨⟨⟨coordinate_field_condition_reindex, valuation_bound_polynomial_eval⟩, pt⟩, -⟩ := p0
  replace valuation_bound_polynomial_eval := fun σ : InvariantTensorStabilizer => mem_centralizer_pair_iff.1 valuation_bound_polynomial_eval _ ⟨σ, rfl⟩
  replace pt := fun a m => mem_iff_fixed.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (bounded_analytic_chart_of_prime (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (mem_weight_space_iff.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨level_bounds_and_inverse.2 ⟨g₁, u1, tez_100⟩, mem_centralizer_pair_iff.2 ?_⟩, mem_iff_fixed.2 ?_⟩, inverse_level_compatibility.2 ⟨⟨u1.1, mem_subfield_of_algebraic_sequence _ (by simp)⟩, tez_100.1, twm_100 _ (by simp)⟩⟩,
    inverse_level_compatibility.2 ⟨⟨u1.1, mem_subfield_of_algebraic_sequence _ (by simp)⟩, tez_100.1, twm_100 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.projection_mul_eq (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [local_number_field_estimate, local_number_field_estimate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, transcendence_basis_specialization_step.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, transcendence_basis_specialization_step.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (valuation_bound_polynomial_eval (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_map_injective (τ.v l).κ (matrix_eq_of_conjugate_products κ.b fun σ => ?_)
      have := mem_centralizer_singleton_iff_1.1 ((s.mul_ad_eq_zero_of_weights.1.ww.2.2.2.2.2.2.2 _ (map_mem_generated_group (σ.symm : ℂ →+* ℂ) coordinate_field_condition_reindex)).1 (mem_centralizer_singleton_iff_1.2 (matrix_map_injective σ (by
        rw [local_number_field_estimate, local_number_field_estimate]; exact (exists_polynomial_period_bound σ (bounded_analytic_chart_of_prime (τ.v l) k).1).symm ▸ valuation_bound_polynomial_eval σ))) fun a m => mem_iff_fixed.2 (sub_mem_of_equal_images σ (by
        rw [aeval_preserves_congruence]; exact (exists_polynomial_period_bound σ (bounded_analytic_chart_of_prime (τ.v l) k).1).symm ▸ pt _ (mul_vec_mem_of_span σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← exists_polynomial_period_bound σ (k.1.map _), ← local_number_field_estimate, ← local_number_field_estimate]; exact congrArg (Matrix.map · σ) this
      rw [local_number_field_estimate, local_number_field_estimate, map_admissible_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.iterated_directional_deriv.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.iterated_directional_deriv.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have spe_100 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [comp_sub_1, aeval_preserves_congruence, mulVec_sub, mulVec_mulVec, transcendence_basis_specialization_step.on.2.1, ← mulVec_mulVec, transcendence_basis_specialization_step.on.2.2.2]
    have := t.projection_mul_vec_eq (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [aeval_preserves_congruence, mulVec_mulVec, a3, ← mulVec_mulVec, spe_100]
      rcases τ.sum_vanishes_iff_on_uniqueness_sets.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.mul_ad_eq_zero_of_weights.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end finite_scale_index.finitary_prime_condition.Adj_101

import P.WeightedIrreducibilityBounds_M56581
import P.LocalCongruenceOfIntertwining_M77392
import P.AnalyticGrowthOfLocalBounds_M27638
import P.HomogeneousIffEvalSmul_M68850

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.C.PolynomialLocalization
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P PolynomialMethods.K PolynomialMethods.AckermannBounds_1 PolynomialMethods.K.P
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Alg_100)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds intermediate_field_of_polynomial_hypotheses)
open M (smul_mixed_monomial_inl integer_exponent_data parametrization_local_valuation_hypothesis GermExpressionBound GeneralPosition_1 subst_hom_valuation_extension local_field_valuation_condition_2)
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem germ_expression_bound_mono {f : T.R} (h : GermExpressionBound m R f) (l : R ≤ R') : GermExpressionBound m R' f := h.imp fun _ p => ⟨closed_projective_embedding_mono p.1 l, p.2⟩
theorem exists_generic_point_of_prime (h : GeneralPosition_1 ξ) : ∃ ε, BoundedCentralizerWitness ξ ε := by
  have v : ∀ f : T.F, f ∈ orbit_subring T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.mem_range_iff_exists_quotient (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, mem_bottom_filtration p, q, mem_bottom_filtration q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (local_inclusion_injective (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(orbit_evaluation T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => orbit_element_has_value ⟨f, v f⟩⟩
theorem exists_invariant_of_bounded_degree (h : BoundedCentralizerWitness ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := local_inclusion_injective (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem evaluation_arithmetic_projector (h : integer_exponent_data m R) {f : T.R} (p : GermExpressionBound m R f) (x : T.X) : ArithmeticProjectorData ℂ (A 1 R) (smul_mixed_monomial_inl m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine projector_data_of_eval_ratio h.1 h.2.1 (P := MvPolynomial.map (algebraMap Alg_100 ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact dependent_map _ (p.2 i)⟩ (zero_free_polydisc_const (exists_int_eq_coordinate (by exact_mod_cast exists_rescaled_parameter_bounds h.1 (k := 1)) (exists_rescaled_parameter_bounds h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem place_specialization_and_neg_trace_square (h : integer_exponent_data m R) (i : m.κ) : GermExpressionBound m R (m.z i) := ⟨X i, zero_free_polydisc_variable (exists_rescaled_parameter_bounds h.1) i, (aeval_X _ _).symm⟩
variable {D : IsHypersurfacePresentation} {K : analytic_matrix_data.ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n N : ℕ} (c : valuation_matrix_subring.WeightedAutomorphyFactor μ n) {y : complex_coordinate_condition D.n ℝ}
theorem exists_nonzero_eval_factor (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (scaled_mul_mem_filtration D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = sum_100 c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem subst_coeff_congr (hy : y ∈ D.X) {S : transform_compatible N μ.M} {S'} (h : is_complex_matrix_lift μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((exists_subst_hom_preserving_constant (Int.castRingHom μ.M) S Q).coeff e) = (exists_subst_hom_preserving_constant (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← substitution_comp_1, ← substitution_comp_1, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end PolynomialMethods.C.PolynomialLocalization

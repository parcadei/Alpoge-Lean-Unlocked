import P.Bounded_M84505
import P.TendstoOfFlatValuationTransfer_M27544

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets

namespace IntermediateFieldIntegers

theorem ultrafilter_map_div {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ultrafilter_map_condition 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, GeometricExtension.normalized_polynomial_eq_iff h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem exists_descended_action {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [Mie_100 K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := finite_dimensional_adjoin_transcendental tt
  have bij := (bound_index.finite_index_condition_42 K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem eval_weighted_homogeneous_scale {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end IntermediateFieldIntegers

open IntermediateFieldIntegers GeometricExtension in
theorem finite_span_bounds_of_integral_span (h : IntegralSpanHypotheses) : FiniteSpanBounds.archimedean_bound_condition_16 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.point_valuation_condition 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, is_term_binary_apply, span_pow_le_derivation_filtration⟩ := h.number_field_valuation_condition_69 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, h_iff_61, hO⟩ := h.subspace_degree Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := hO K Ω δ T h_iff_61
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 h_iff_61, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, -⟩ := hO _ _ _ (S n) a
    obtain rfl := lift_unique_of_jacobian b mixed_anticommutator_eq_scaled_delta
    rw [degree_eq_finrank (h.finite_subfield_condition _ _ _ _ y2).1, Nat.cast_le]
    exact (h_le_4472 (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := exists_descended_action δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.finite_subfield_condition K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((delta_le_initial_mul_pow_two z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, valuation_algebra_map, degree_weight_3⟩ := h.polynomial_data_10 K Ω Φ δ T M d₀ _ (cubic_parameter_bound.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' wed_100 hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← is_term_binary_apply, valuation_algebra_map]
    simp [x0, n0]
  · push_cast
    rw [eval_weighted_homogeneous_scale x0 n0, ← hd, ← valuation_algebra_map, ← degree_weight_3, is_term_binary_apply, span_pow_le_derivation_filtration, wed_100, hc, hδ, ultrafilter_map_div hl, ← map_pow, ← map_mul, ultrafilter_map_div hl]
    rfl

end w_arith.UniformTestBounds.FiniteSpanBounds

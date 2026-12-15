module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.ScaledCoordinateEstimate_M49442
public import P.NormBaseSqLeCardMulScale_M73045
public import P.GaloisWeightBoundOfScale_M72396
public import P.DistinguishedPairingLowerBound_M87912
public import P.GaloisWeightBoundOfScale_M20289

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submodule_le_of_prime_scale (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : PrimeSumParameters_1 L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.preserves_product_and_polynomial →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.measure_scale_2 i)) →
      E.EncodingSizeBounds m (E.frame_vanishing_and_independence v) q → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence v) → E.RelativeDifferentialPointData m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.arithmetic_measure_constant * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence v) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := scaled_coordinate_estimate hH k
  obtain ⟨mul_106, c2, h2⟩ := gamma_le_pairing_add_error hH (k + 3)
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, curve_point_vanishing_of_fiber_hypotheses, h3⟩ := pairing_iterate_lower_bound hH (k + 3)
  obtain ⟨scaled_product_le_scaled_sq, integer_ring_criterion_of_saturation, h4⟩ := distinguished_pairing_lower_bound hH (k + 3)
  obtain ⟨connected_invariant_open_comparison, curve_point_bound_of_auxiliary_bounds, h5⟩ := tensor_pairing_lower_bound hH (k + 3)
  refine ⟨max (max mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (max scaled_product_le_scaled_sq connected_invariant_open_comparison), max (max c0 (max c2 curve_point_vanishing_of_fiber_hypotheses)) (max integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm h_loc_17113 hmn hi hσ h_loc_8049 h_le_6533 hα0 h_le_7214 h_loc_19048 h_loc_15316 h_mem_1440 h_le_8100 hq hX
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have h_loc_209 : ∀ {m r : ℕ} {a : galois_weight_type L} {δ δ' : ℝ}, δ ≤ δ' → E.galois_weight_bound_1 m r δ a → E.galois_weight_bound_1 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have matrix_bound_of_spectral_control : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.beta_condition
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have h_loc_21736 : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm h_loc_17113 hmn
    hi hσ h_loc_8049 h_le_6533 hα0 h_le_7214 h_loc_19048 h_loc_15316 h_mem_1440 h_le_8100 hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (h_loc_209 (matrix_bound_of_spectral_control (le_max_of_le_left (le_max_left _ _))) hF)
  have spe_100 := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (h_loc_209 (matrix_bound_of_spectral_control (le_max_of_le_left (le_max_right _ _))) hF)
  have finite_prime_condition_of_max_valuation_diff := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_loc_209 (matrix_bound_of_spectral_control (le_max_of_le_right (le_max_left _ _))) hF)
  have integral_polynomial_hypothesis_of_aux_conditions := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_loc_209 (matrix_bound_of_spectral_control (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

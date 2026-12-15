module
public import P.WeightedSequenceElement_M13559
public import P.UltrascaleSqrtBound_M45790
public import P.SequenceReindexUniformization_M38298

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem add (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      ∀ {m : ℕ} (C : characteristic_locus → Fin m), siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      observable_relation C (fun ω => (F.X.V ω, F.X.A ω)) →
      observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weighted_sequence_element F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weighted_sequence_element F ⊞₂ coloring_weight F C)) := by
  intro k
  obtain ⟨shifted_commutator_sandwich_eq_zero, c1, h1⟩ := ArithmeticMeasures_1.uniform_selected_coordinates hH (k + 1)
  obtain ⟨mul_106, c2, h2⟩ := ArithmeticMeasures_1.sequence_reindex_uniformization hH (k + 1)
  refine ⟨max shifted_commutator_sandwich_eq_zero mul_106, max c1 c2, ?_⟩
  intro E hE F hF m C hC hCf h_mem_990
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_209 : ∀ {m r : ℕ} {a : galois_weight_type L} {δ δ' : ℝ}, δ ≤ δ' → E.galois_weight_bound_1 m r δ a → E.galois_weight_bound_1 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions
    exact (h q q' X X' e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions).trans hδ
  have matrix_bound_of_spectral_control : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_loc_209 (matrix_bound_of_spectral_control (le_max_left _ _)) hF) C hC hCf h_mem_990
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (h_loc_209 (matrix_bound_of_spectral_control (le_max_right _ _)) hF) C hC hCf h_mem_990
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.beta_condition
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h_loc_21736 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1

end

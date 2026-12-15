import Mathlib
import P.PeriodEvaluationUniformBound_M25284
import P.OneMatrixAction_M96409
import P.RootPairingCases_M72181
import P.WeierstrassDerivativeIndependence_M34209
import P.LocalAnalyticSublevelBound_M77440
import P.DifferentialRegularityHolds_M87250

set_option autoImplicit false

namespace differential_continuity_condition.is_regular_within_at
open Matrix Complex Filter Topology SiegelGeometry

variable {g : ℕ} {Δ : Subgroup (GermExpressionBound g)}

private lemma eliminant_scale_eq {M : ℕ} {τ τ' : WittCoordinateLift g} {t : ℂ} (T : Finset (FiniteRelationWitnesses g M))
    (h : number_field_evaluation_estimate M τ' = t • number_field_evaluation_estimate M τ) : exists_bounded_eliminant_of_invariant_family M T τ' = t ^ T.card * exists_bounded_eliminant_of_invariant_family M T τ := by
  simp only [exists_bounded_eliminant_of_invariant_family, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma norm_eliminant_le_1 {M : ℕ} (T : Finset (FiniteRelationWitnesses g M)) (τ : WittCoordinateLift g) :
    ‖exists_bounded_eliminant_of_invariant_family M T τ‖ ≤ ‖number_field_evaluation_estimate M τ‖ ^ T.card := by
  rw [exists_bounded_eliminant_of_invariant_family, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (number_field_evaluation_estimate M τ) i

private lemma witt_condition_eliminant {M : ℕ} (hθ : ∀ i, witt_function_condition fun τ : WittCoordinateLift g => number_field_evaluation_estimate M τ i)
    (T : Finset (FiniteRelationWitnesses g M)) : witt_function_condition (exists_bounded_eliminant_of_invariant_family M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [witt_function_condition, exists_bounded_eliminant_of_invariant_family, differentiableOn_const]
  | insert i T hi ih =>
    simp only [witt_function_condition, exists_bounded_eliminant_of_invariant_family, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

theorem lift_unique_of_jacobian {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hL : Sig_100 g M 𝒯) {𝔩 : Lie g} {τ₀ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ₀)
    (hΔ : FiniteIndexStabilizerSubgroup M (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) Δ) : ∃ C : ℕ, ∀ k : ℕ, ∃ E : Finset (WittCoordinateLift g), ↑E ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ dyadic_quadratic_valuation_bound 𝔩 τ₀ ∧
      ∀ u, LocalInvariantPeriodFunction (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) Δ M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, u τ = 0 := by
  classical
  have h2 := binary_map_spec
  have h3 := root_pairing_cases
  have h4 := weierstrass_derivative_independence
  have abv_100 := local_analytic_sublevel_bound
  have h_loc_9582 := differential_regularity_holds_1
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have h_loc_6163 : τ₀ ∈ exi_130 g := hN.1
  have hws : analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ exi_130 g := fun τ hτ => hτ.1
  obtain ⟨T, hT, h_ne_zero_192⟩ := hB.exists_bounded_eliminant_of_invariant_family τ₀ h_loc_6163
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, h_arg_6930, hKc, hK⟩ := filtered_independent_frame hL hN hΔ hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, h_le_3072, h_loc_22055⟩ := hΦ.inv
  have h_mem_943 : ∀ x ∈ D, Φ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := fun x hx => hΦ.prime_degree_bounds_map_cast_int_matrix ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have h_loc_11346 := (h_loc_9582 g M 𝒯 hL (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, witt_function_condition fun τ : WittCoordinateLift g => number_field_evaluation_estimate M τ i := hB.integral_of_derivation_valuation_bounds
  have hwc : ContinuousOn (fun x => ‖number_field_evaluation_estimate M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (h_loc_11346 _ (hθ i)).continuousOn).norm
  have h_loc_10126 : ∀ x ∈ D, 0 < ‖number_field_evaluation_estimate M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (h_mem_943 x hx)))
  have h_subset_94 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.prime_degree_bounds_map_cast_int_matrix]; exact h_arg_6930 hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [h_loc_22055 x hx]
    exact hx
  have h_loc_18231 : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (h_le_3072.mono (h_arg_6930.trans hws))
  obtain ⟨C₆, h_loc_16794⟩ := abv_100 _ D (Ψ '' K) _ hΦ.op h_loc_18231 h_subset_94 hwc h_loc_10126
  refine ⟨C₆ * (4 ^ g + 1) ^ dyadic_quadratic_valuation_bound 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, h_arg_10787, h_arg_2136, h_loc_16118⟩ := h_loc_16794 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact h_mem_943 x (h_arg_10787 hx)
  · refine Finset.card_image_le.trans (h_arg_2136.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := h_loc_11346 _ ((witt_condition_eliminant hθ T).pow (k + 1))
  have hf2 := differentiable_on_chart_comp hΦ hu.integral_of_derivation_valuation_bounds
  have house_zero_2 : ∀ x ∈ E₀, exists_bounded_eliminant_of_invariant_family M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have permutation_cycle_constraint : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀,
      ‖exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ‖ ≤ s * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, ‖exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have h_loc_20515 : τ' ∈ Φ '' D := by rw [hΦ.prime_degree_bounds_map_cast_int_matrix]; exact h_arg_6930 hτ'
      obtain ⟨x, hx, rfl⟩ := h_loc_20515
      have hxs : Φ x ∈ exi_130 g := hws (h_mem_943 x hx)
      have key : ‖exists_bounded_eliminant_of_invariant_family M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖number_field_evaluation_estimate M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        h_loc_16118 (fun y => exists_bounded_eliminant_of_invariant_family M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) house_zero_2
          (fun y hy => hPs (Φ y) (h_mem_943 y hy)) x ⟨Φ x, hτ', h_loc_22055 x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  (hΔ.le hγ) (Φ x) hxs
      have e1 : exists_bounded_eliminant_of_invariant_family M T (arithmeticAction_1 γ.1 (Φ x)) ^ (k + 1) * u (arithmeticAction_1 γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (exists_bounded_eliminant_of_invariant_family M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [eliminant_scale_eq T ht,               hu.inv _ (h_mem_943 x hx) _ hτ t ⟨⟨γ, hγ, rfl⟩, ht⟩, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖exists_bounded_eliminant_of_invariant_family M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖number_field_evaluation_estimate M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨SeparatingPolynomialData, h_loc_20016⟩ := hu.bdd
  have hP0 : ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀,
      ‖exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ‖ ≤ max SeparatingPolynomialData 0 * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖exists_bounded_eliminant_of_invariant_family M T τ‖ ≤ ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g) := hcard ▸ norm_eliminant_le_1 T τ
    rw [norm_mul, norm_pow]
    calc ‖exists_bounded_eliminant_of_invariant_family M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max SeparatingPolynomialData 0 * ‖number_field_evaluation_estimate M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((h_loc_20016 τ hτ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max SeparatingPolynomialData 0 * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have h_loc_21592 : ∀ j : ℕ, ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀,
      ‖exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ‖ ≤ max SeparatingPolynomialData 0 / 2 ^ j * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := permutation_cycle_constraint _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max SeparatingPolynomialData 0 / 2 ^ j * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max SeparatingPolynomialData 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => h_loc_21592 j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.prime_degree_bounds_map_cast_int_matrix]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (h_mem_943 y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ h_ne_zero_192)
  · exact h x hx

end differential_continuity_condition.is_regular_within_at

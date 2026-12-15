module
public import P.ExistsNonnegUniformBound_M14122
public import P.LogExpEstimate_M66366
public import P.ResidueFactorizationHolds_M03574
public import P.ConcatenateIntervalsBound_M72443

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem invariant_pair_transport_y {w : FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.InvariantPairApproximation sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem refined_approximation_shift (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f (k + k₀) - k') h η =
      RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f (k + k₀) - k') = RootEnumerationCertificate.shift (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f k - k') (-k₀) := by
    funext j k
    simp [RootEnumerationCertificate.shift, RootEnumerationCertificate.exists_refined_invariant_approximation, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, RootEnumerationCertificate.concatenate_intervals_shift _ hh hη]

theorem exists_uniform_growth_threshold : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS differential_coefficient_eval : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ differential_coefficient_eval → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc sc' : RationalUltrascale) (h : ℝ) (k₀ : ℤ), ResidueDerivationData differential_coefficient_eval B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc' →
      UltrascalePowerBounds ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → ultrascale_measure_condition w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n p → ∀ J : w.InvariantPairApproximation sc q p,
        ∃ J' : w.InvariantPairApproximation sc' q p, J'.Y = J.Y) →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ adjoin_complex_parameters cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → NumberFieldApproximationData η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ adjoin_complex_parameters → (2 : ℝ) ^ adjoin_complex_parameters ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      weighted_count_estimate (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      ultrascale_encoding w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (level_sequence e₀ adjoin_complex_parameters) E ρ o ε →
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.InvariantPairApproximation sc q (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.uniform_pair_approximation J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := ModularMeasureBounds_1.log_exp_estimate_1
  refine ⟨c₀, fun A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B
  refine ⟨x₀, fun x hx η hη complex_coordinates n hn hnx w sc sc' h k₀ h_loc_24702 hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471 hSE hSup blo_104 q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
    r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg exh_100 h_arg_3230 h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, h_loc_13532, hsup, D₁, R₁, o₁, ε₁, h_le_6526, hR₁, hlo_101, ⟨s⟩⟩ :=
    hx₀ x hx η hη complex_coordinates n hn hnx w sc sc' h k₀ h_loc_24702 hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471 hSE hSup q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
      r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg exh_100 h_arg_3230 h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _) h_loc_24702.scale_pow_le_2
  have hT := fun α : Fin N × Fin n × Fin M' => blo_104 q _ (h_loc_13532 α) (J α)
  choose J' hJ' using hT
  let invariant_pair_approx : ∀ α : Fin N × Fin n × Fin M',
      w.InvariantPairApproximation sc' q ((RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1).concatenate_intervals (h * Real.exp (-(k₀ * η))) η) :=
    fun α => refined_approximation_shift (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have h_loc_10492 : ∀ α, (invariant_pair_approx α).Y = (J α).Y := fun α => (invariant_pair_transport_y _ _).trans (hJ' α)
  have key := ModularMeasureBounds_1.residue_factorization_holds s h_loc_22471 hlq hsup h_le_6526 hR₁ invariant_pair_approx X hX
  have h_loc_9239 : w.invariant_approximation_element J X = w.invariant_approximation_element invariant_pair_approx X := by
    unfold FlatUltrafilterModel.invariant_approximation_element
    congr 1
    funext α
    rw [h_loc_10492 α]
  rw [h_loc_9239]
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono _ key le_rfl le_rfl hlo_101

end ExtendedRiemannHypothesis_1.FiniteEntropy_1

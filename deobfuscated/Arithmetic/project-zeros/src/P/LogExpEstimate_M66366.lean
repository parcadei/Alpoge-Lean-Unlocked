module
public import P.ExistsNonnegUniformBound_M14122
public import P.AffineRelationSubConst_M89025
public import P.ExponentialGrowthEstimate_M72101
public import P.DistFinsetSumLeSumDist_M50680

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1

def logarithmic_growth_condition : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS differential_coefficient_eval : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ differential_coefficient_eval → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc sc' : RationalUltrascale) (h : ℝ) (k₀ : ℤ), ResidueDerivationData differential_coefficient_eval B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc' →
      UltrascalePowerBounds ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → ultrascale_measure_condition w sc' (h * Real.exp (-(k₀ * η))) η cS →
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
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', nonnegative_function_family_bound n ((RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1).concatenate_intervals h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.InvariantPairApproximation sc' Q ((RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1).concatenate_intervals (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (RationalBoxApproximation w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def split_middle_fin_equiv (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem log_exp_estimate_1 : logarithmic_growth_condition := by
  obtain ⟨c₁, hF⟩ := logarithmic_growth_condition_holds
  obtain ⟨c₂, hM⟩ := exponential_growth_estimate
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B
  refine ⟨max x₁ x₂, fun x hx η hη complex_coordinates n hn hnx w sc sc' h k₀ h_loc_24702 hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471 hSE hSup q _ tangent_size_one_of_height_axioms
    rat_norm_inv_two_le_one r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg exh_100 h_arg_3230 h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow hD
    hR st => ?_⟩
  obtain ⟨hlq, h_loc_13532, h_cont_47, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη complex_coordinates n hn hnx w sc sc' h k₀ h_loc_24702 hk₀ h_arg_4797
    hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471 hSE hSup q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg exh_100 h_arg_3230
    h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, h_le_6526, hR₁, hε₁, hlo_101, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη complex_coordinates n hn hnx w sc sc' h k₀
    h_loc_24702 hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471 hSE hSup q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg
    exh_100 h_arg_3230 h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow hD hR st
  have house_zero_2 : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g (split_middle_fin_equiv N r n M' hr (Sum.inr b)).1 k -
        ((split_middle_fin_equiv N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, h_loc_13532, h_cont_47, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, h_le_6526, hR₁, hlo_101, ?_⟩
  exact modular_log_condition_holds (split_middle_fin_equiv N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1) h_loc_22471 hlq hε₁ house_zero_2
    (fun b => hcell _ (Nat.le_add_right r _)) s

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1

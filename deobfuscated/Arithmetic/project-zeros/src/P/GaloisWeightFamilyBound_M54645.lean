module

public import P.SmallRangeSequence_M22798
public import P.GaloisFieldMeasureCondition_M09036
public import P.NumberFieldCoordinateConditions_M29115
public import P.FoldEqFilterOfZero_M41946

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ExtensionDistribution in
theorem galois_weight_family_bound_1 {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c cH c'' c' : ℕ} {B : ℝ}
    (h_mem_1800 : galois_uniform_bound L (c + 10) cH) (S : ResidueDerivationData w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) (hq : ∀ i, SmallRangeSequence w sc m (q i))
    (hX : ∀ i, siegel_uniformization_1 (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.galois_approximation_condition (RationalUltrascale.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.conjugate_integer_family 1 (X i))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => κ i • ExtensionDistribution.pow_100 h_mem_1800 S (a i) (q i) (X i)) := by
  classical
  have hT := S.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨exists_normalized_moment_derivative, hdc, h_loc_6340⟩ := S.elliptic_relation_descent
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := by linarith
  have hlo_168 : ∀ i, Num_100 w sc c B (a i) (q i) := fun i => prime_window_of_map (ht i) (hq i)
  have h_loc_8523 : ∀ i β, nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a i β) := fun i β => by
    rw [RationalUltrascale.depth_index (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, h_mem_1067⟩ := ht i
    exact (h_mem_1067 β).1
  have hω : w.GeneratedFunctionAlgebra (RationalUltrascale.depth sc m).ω := S.thin.generated_algebra_of_ideal_bounds
  obtain ⟨-, -, -, -, h_le_8167⟩ := LogEstimates.inverse_power_scale_bounds hT S.one_le_bound S.hc S.combined_constant_le S.hc' S.scale_pow_le_lambda
  have aeval_smul_of_homogeneous_2 := LogEstimates.large_scale_product_bound hT S.one_le_bound exists_normalized_moment_derivative hdc h_loc_6340 S.combined_constant_le S.hc' S.scale_pow_le_lambda
  have h_loc_10737 : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have hme_102 : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ pol_110 (by omega))
  have h_loc_24662 : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hme_102
  have blo_104 : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.EquivariantApproximation (RationalUltrascale.depth sc m).ω p.2 (q p.1) (RationalUltrascale.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.extension_set_of_finset * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (RationalUltrascale.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (exists_glued_residue_data h_mem_1800 S (hlo_168 p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨complex_sequence_estimate, hJ1⟩ := EquivariantCones.exists_equivariant_approximation_same_value w (least_depth_family_bound (hlo_168 i) β) (least_depth_le (hlo_168 i) (ht i) (hq i))
      (exists_glued_residue_data h_mem_1800 S (hlo_168 i) β)
    obtain ⟨mutual_dependence_and_separation_1, hJ2⟩ := EquivariantCones.equivariant_approximation_enlarge w (e₁ := (sc.T ^ (c + 10))⁻¹) complex_sequence_estimate (h_loc_8523 i β) (κ i) (hκ i) hω
      h_loc_10737 (one_le_pow₀ pol_110) (by have := S.one_le_bound; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)) (by positivity) aeval_smul_of_homogeneous_2
    obtain ⟨continuous_derivative_bound_3, complex_real_data⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.extension_set_of_finset * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (RationalUltrascale.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) mutual_dependence_and_separation_1
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact h_le_8167) (by linarith)
    exact ⟨continuous_derivative_bound_3, fun Z => by rw [complex_real_data, hJ2 Z, hJ1]⟩
  choose J hJY using blo_104
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let reindex_coefficients : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ reindex_coefficients, a' p = 0 := fun p hp => by simpa [reindex_coefficients] using hp
  have hs : ∀ p, nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a' p) := fun p => (h_loc_8523 p.1 p.2).smul (κ p.1)
  have hN : (reindex_coefficients.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : reindex_coefficients.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, card_aut_eq_card_coordinates] at h1
    calc (reindex_coefficients.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans h_loc_6340) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := LogEstimates.inverse_power_error_bound_2 (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have h_loc_9650 : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) pol_110
    have h2 := one_le_pow₀ (n := c + 10) pol_110
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.extension_set_of_finset * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.one_le_bound
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg h_loc_15926 (by positivity)) (Real.log_nonneg h_loc_9650))
  have trace_bound_of_entry_bounds := LocalIntegration_3.generated_algebra_finite_support w (sc := RationalUltrascale.depth sc m) hω reindex_coefficients ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.eval_fderiv_eq_sum]; exact hε) (by show _ ≤ sc.e; rw [S.eval_fderiv_eq_sum]; exact he)
    (fun h1 => by
      show LocalIntegration_3.scale_parameter_condition _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.eval_fderiv_eq_sum, S.kernel_eq_sum]
      exact LogEstimates.exponent_gap_estimate hT S.one_le_bound exists_normalized_moment_derivative hdc h_loc_6340 (by exact_mod_cast h1) hN S.combined_constant_le S.hc' S.scale_pow_le_lambda)
    X hX
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => κ i • ExtensionDistribution.pow_100 h_mem_1800 S (a i) (q i) (X i)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun γ => prime_power_fiber_scaling_finset_sum Finset.univ fun τ' =>
        if h : (γ, τ') ∈ reindex_coefficients then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [prime_power_sum_eq_sum_components h_mem_1800 S (hlo_168 γ), Ari_102.PrimeLocalAnalysis.PrimeAverages.smul_finset_sum_character]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ reindex_coefficients
    · rw [dif_pos hl, hJY (γ, τ')]
      have eva_108 : a γ τ' ≠ 0 := by
        intro h0
        simp only [reindex_coefficients, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg eva_108]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [reindex_coefficients, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, Ari_102.MetricCone.nnreal_zero_smul]
      · rw [if_pos ha, Ari_102.MetricCone.smul_zero_1]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  exact trace_bound_of_entry_bounds

open ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ExtensionDistribution in
def arithmetic_family_of_bounds {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c cH c'' c' : ℕ} {B : ℝ} (h_mem_1800 : galois_uniform_bound L (c + 10) cH)
    (S : ResidueDerivationData w sc c cH c'' c' B) : EquivariantArithmeticFamily w sc c B where
  pow_100 := ExtensionDistribution.pow_100 h_mem_1800 S
  eqv := by intro m q _ a ht hq; exact power_basis_equivariant h_mem_1800 S ht hq
  preserved_under_nonneg_shift := by intro m q _ a X ht hq hX; exact power_basis_mem_polar_cone h_mem_1800 S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact power_basis_bounded_parameter h_mem_1800 S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact power_basis_error_bound h_mem_1800 S X ht hq hX
  zero := by intro q _ X; exact different_bound_zero_1 h_mem_1800 S q X
  parameter_estimate := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact galois_weight_family_bound_1 h_mem_1800 S m a q X κ hν ht hq hX hκ

theorem auxiliary_parameter_size (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (rational_scale_1 : RationalUltrascale) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.parameter_size_condition rational_scale_1.ω ⌊rational_scale_1.lo⌋₊ (rational_scale_1.T ^ c')⁻¹ → rational_scale_1.Y ≤ 2 * rational_scale_1.lo → rational_scale_1.lo = (⌊rational_scale_1.lo⌋₊ : ℝ) →
      100 ≤ T' → w.extension_set_of_finset ^ 10 ≤ T' → T' ^ c' ≤ rational_scale_1.T → 1 ≤ n' → (n' : ℝ) * Real.log rational_scale_1.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ rational_scale_1.lo → (B * T') ^ c' ≤ rational_scale_1.ω.Λ →
      ∃ (c'' : ℕ) (sc : RationalUltrascale), c'' ≤ c' ∧ sc.ω = rational_scale_1.ω ∧ sc.lo = rational_scale_1.lo ∧ sc.Y = rational_scale_1.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (EquivariantArithmeticFamily w sc c B) := by
  obtain ⟨cH, h_mem_1800⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w rational_scale_1 T' n' B h_loc_5707 hY hlo hT extension_size_le h_loc_10516 hn h_loc_24771 hB h_le_4730 hΛ
  have pol_110 : (1 : ℝ) ≤ T' := by linarith
  have adj_101 : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, det_eq_weight_two_minor, h_le_7763, h_le_1065, -⟩ := LogEstimates.inverse_power_scale_bounds (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : RationalUltrascale := ⟨rational_scale_1.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    rational_scale_1.lo, rational_scale_1.Y, rational_scale_1.exists_computable_growth_exponent, hn, h_loc_24771, hT, h_le_1065, inv_pos.2 (pow_pos adj_101 _), hs1, inv_pos.2 (pow_pos adj_101 _),
    det_eq_weight_two_minor, h_le_7763⟩
  have h_le_2307 : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_le_7681 : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_loc_23778 : T' ^ cH ≤ rational_scale_1.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ pol_110 h_le_7681
    have h2 : (1 : ℝ) ≤ rational_scale_1.T := (one_le_pow₀ pol_110).trans h_loc_10516
    exact (h1.trans h_loc_10516).trans (le_self_pow₀ h2 (by omega))
  have S : ExtensionDistribution.ResidueDerivationData w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, hundred_le_thirtieth_power := hT, extension_set_le := extension_size_le
      thin := com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.mono w (inv_anti₀ (pow_pos adj_101 _) h_loc_23778) h_loc_5707
      valuation_identity := hlo, scale_bounds_1 := hY, one_le_bound := hB, pow_le_lower_cutoff := h_le_4730, scale_pow_le_lambda := hΛ, eval_fderiv_eq_sum := rfl, τ_eq := rfl, kernel_eq_sum := rfl
      combined_constant_le := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨arithmetic_family_of_bounds h_mem_1800 S⟩⟩

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

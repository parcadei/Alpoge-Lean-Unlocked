module

public import P.DyadicRootCertificates_M44890
public import P.SeparatedScaleBounds_M23067
public import P.CardCarryLe_M47553
public import P.ExistsLogScale_M96429
public import P.IntegrableIndicatorInvIoc_M45220

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_certificate_exponent : ∃ c : ℕ, ∀ {h₀ : ℕ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ × Fin (2 ^ h₀) → ℕ} [∀ x, NeZero (q x)]
    {D R o ε S S₁ hle_112 : ℝ},
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    (∀ x, zc ≤ Real.log (q x)) → (∀ x, Real.log (q x) ≤ z) → 1 ≤ z →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ x, Real.log (q x) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : RationalBoxApproximation w sc h η (dyadic_root_family h₀ P) q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (dyadic_root_certificates h₀ P) q D R o (ε + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        s'.y = s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_family h₀ P)) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_certificates h₀ P)) s'.y lo (U - 5 * Real.log sc.T) (2 * δ + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc) := by
  obtain ⟨c, hc⟩ := certificate_family_comparison
  refine ⟨c, ?_⟩
  intro h₀ w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 hT he hS hP hh hη hk bounded_integral_weighted_coeff hz coordinate_height_bound_one hcard
    h_loc_4634 hR hS₁ hD h_mem_2319 hlo h_loc_6987 h_cont_80 dedekind_valuation hU s
  have h_le_5228 : (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) = 2 ^ h₀ * (Fintype.card σ : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hk' : (0 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hk
  have hX : (0 : ℝ) ≤ m * ((k₁ - k₀ : ℤ) * η) := by positivity
  have hsum : ∑ x : σ × Fin (2 ^ h₀),
      prime_power_residue_family_condition.weight_pair_discrepancy sc.n (root_window_weight h η (dyadic_root_family h₀ P) x) (root_window_weight h η (dyadic_root_certificates h₀ P) x) ≤
        (Fintype.card (σ × Fin (2 ^ h₀)) : ℝ) * Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), h_le_5228, Fintype.sum_prod_type]
    calc _ ≤ ∑ _α : σ, (m * ((k₁ - k₀ : ℤ) * η) : ℝ) :=
          Finset.sum_le_sum fun α _ => dyadic_window_weight_bound sc.n h₀ hP hh hη hk α
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have h_loc_19612 : 1 ≤ Fintype.card (σ × Fin (2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_cont_80 (Nat.two_pow_pos _)
  obtain ⟨s', hs'⟩ := hc (dyadic_root_certificates h₀ P) (Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀)) hT he hS
    (dyadic_root_affine_relation h₀ hP) bounded_integral_weighted_coeff hz coordinate_height_bound_one (by rw [h_le_5228]; exact hcard) h_loc_4634 hR (by rw [h_le_5228]; exact hS₁) hD h_mem_2319
    hlo h_loc_6987 h_loc_19612 dedekind_valuation (Real.sqrt_nonneg _) (dyadic_root_affine_relation_1 h₀ hP) hsum s
  refine ⟨s', hs', fun δ hδ => ?_⟩
  rw [hs']
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1)
  refine prime_power_residue_family_condition.invariant_family_expansion_estimate hT ?_ ?_ hU s.y ?_ hδ
  · rw [h_le_5228]
    have h0 : (0 : ℝ) ≤ 2 ^ h₀ * (Fintype.card σ : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_right h0 coordinate_height_bound_one) hcard
  · intro x j μ
    simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals]
    split_ifs
    · exact dyadic_certificate_le_family h₀ P x j _
    · exact le_rfl
  · intro Q _ _ hQ x
    exact ⟨(hS _ (dyadic_root_affine_relation h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2]),
      (hS _ (dyadic_root_affine_relation_1 h₀ hP x)).1 (Q x) (hQ x).1 (by linarith [(hQ x).2])⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

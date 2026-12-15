module

public import P.PowFinrankMulLePlaceProd_M22113
public import P.ExistsCertificateExponent_M85646

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

theorem finite_ball_condition_mono {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (h_loc_12483 : U' ≤ U)
    (hS : finite_ball_condition w sc h η m k₀ k₁ lo U zc) : finite_ball_condition w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans h_loc_12483), fun q _ a b => h2 q a (b.trans h_loc_12483)⟩

theorem scale_error_le_1 : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {D R o ε S S₁ hle_112 : ℝ} (e j h₀ : ℕ),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (dyadic_root_certificates h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112))
          (2 ^ h₀ * (o + 70 * hle_112))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_certificates h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc) := by
  obtain ⟨c₁, hI⟩ := exists_modular_scale_bound
  obtain ⟨c₂, h_loc_13445⟩ := exists_certificate_exponent
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ hle_112 e j h₀ hT he hS hP hh hη hk bounded_integral_weighted_coeff h_lt_176 coordinate_height_bound_one h_loc_6340 h_loc_4634
    h_mem_621 hsq h_le_1860 hR hD hU hUT hlo h_le_1280 hcard h_loc_12820 h_le_8852 hj1 hj2 h_loc_23651 s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have ten_101 : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ pol_110 hc'))
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_425 : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_loc_3903
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have par_101 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have h_le_1780 : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 h_loc_3903]
  have h_le_3419 : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right par_101 h_loc_3903]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_loc_3603 : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_loc_5649 : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [h_loc_3603]; exact mul_le_mul_of_nonneg_right h_loc_5649 h_loc_5194
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (ten_101 c₁ (le_max_left _ _)) hS hP bounded_integral_weighted_coeff h_lt_176 coordinate_height_bound_one h_loc_6340 h_loc_4634 h_mem_621 hsq h_le_1860 hR hD
    (by linarith) h_le_1780 h_le_1280 hcard h_loc_12820 h_le_8852 hj1 hj2 h_loc_23651 s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have h_loc_10168 : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have h_loc_14363 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at h_loc_6340 ⊢; exact (mul_le_mul_of_nonneg_right h_loc_10168 hcz).trans h_loc_6340
  have h_mem_895 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at h_mem_621 ⊢; exact (mul_le_mul_of_nonneg_right h_loc_10168 hcz).trans h_mem_621
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_loc_4634.power_lower_bound
  have hδr : hle_112 ≤ 1 := h_loc_4634.inv_le_one_1
  have h_le_7489 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_le_4414 : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) h_le_7489
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112) ≤ S₁ / 2 := by
    linarith
  have h_loc_17854 : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [h_loc_4634.bound_refl]
    linarith
  have hSup := finite_ball_condition_mono (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := h_loc_13445 (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (ten_101 c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => bounded_integral_weighted_coeff) (fun _ => hlq.trans h_lt_176) coordinate_height_bound_one h_loc_14363 h_loc_4634 hRh h_mem_895
    h_loc_17854 (fun _ => by nlinarith) h_le_3419 h_le_1280 hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc := by
    ring
  rw [e1, e2] at key
  exact key

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

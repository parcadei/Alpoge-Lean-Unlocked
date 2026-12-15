module

public import P.ConeSumLeAdd_M91343
public import P.FinsetSumMemCone_M52545
public import P.SiegelUniformizationCoordinate_M48199
public import P.ExistsGroupFactorization_M78171

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis ModularSum

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → ValuativeRankOneBounds g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem joint_of_uniform_pi {X : ∀ α, characteristic_locus → ZMod (q α)} (hU : siegel_uniformization_1 fun ω α => X α ω) : joint_observable_condition X := by
  refine ⟨fun α => (siegel_uniformization_coordinate_3 hU α).1, fun c => ?_⟩
  have h1 : thi_100 (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, thi_100 (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(siegel_uniformization_coordinate_3 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

theorem prime_scale_family_bound (ST : GaloisApproximationFamily w sc g S hi q J P s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, characteristic_locus → ZMod (ST.exponents α)) (hU : siegel_uniformization_1 fun ω α => U α ω)
    (Y : ∀ α, characteristic_locus → ZMod (ST.D α * ST.h ^ 2)) (hY : siegel_uniformization_1 fun ω α => Y α ω)
    (Z : characteristic_locus → ∀ α, ZMod (q α)) (int_109 : siegel_uniformization_1 Z) :
    isi_100 ((w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂ w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) Y) ⊞₂
            exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := scale_separation_estimate_1 ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with h_arg_12730
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : siegel_uniformization_1 fun ω α => (fun α ω => Z ω α) α ω := int_109
  have hI : joint_observable_condition (fun α ω => Z ω α) := joint_of_uniform_pi hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (siegel_uniformization_coordinate_3 hZ' α).1
  have par_101 : isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts w.A.toNormalizedMeasureAction ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = Real.log (q α) := by
            rw [(siegel_uniformization_coordinate_3 hZ' α).H, ZMod.card]
          have h_ne_zero_173 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact Real.log_natCast_nonneg _
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_ne_zero_173 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) s')
        = √(isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt par_101
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have h_le_7863 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have h_lt_985 : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left h_le_7863 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ isi_100 (w.weighted_approximation_family ST.MatrixParameterBounds s' U ⊞₂ w.weighted_approximation_family ST.local_section_transform s' Y) + isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) s') :=
        Ari_102.PrimeLocalAnalysis.polynomial_point_condition.uniformization_weighted_bound _ _
    _ ≤ (isi_100 (w.weighted_approximation_family ST.MatrixParameterBounds s' U) + isi_100 (w.weighted_approximation_family ST.local_section_transform s' Y)) + isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => Z ω α) s') := by
        gcongr; exact Ari_102.PrimeLocalAnalysis.polynomial_point_condition.uniformization_weighted_bound _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end com_125

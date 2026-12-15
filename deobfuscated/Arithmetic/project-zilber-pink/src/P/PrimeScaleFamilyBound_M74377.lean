module
public import P.ResidueFamilyCompatibility_M83297
public import P.FinsetSumMemCone_M52545
public import P.SiegelUniformizationCoordinate_M48199
public import P.ExistsGroupFactorization_M33830

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem prime_scale_family_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α)) (hU : siegel_uniformization_1 fun ω α => U α ω)
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) (hY : siegel_uniformization_1 fun ω α => Y α ω)
    (Z : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (int_109 : siegel_uniformization_1 Z) :
    isi_100 ((w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂ w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) Y) ⊞₂
            exists_iterate_close_to_constant w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := scale_separation_estimate_1 ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with h_arg_12730
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : siegel_uniformization_1 fun ω α => (fun α ω => Z ω α) α ω := int_109
  obtain ⟨h_loc_1831, hI⟩ := joint_iff_marginals_and_independence.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (h_loc_1831 α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have par_101 : isi_100 (exists_iterate_close_to_constant w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← pairing_self_eq_norm_sq, bilinear_form_convex_lifts w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(h_loc_1831 α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have h_ne_zero_173 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_ne_zero_173 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : isi_100 (exists_iterate_close_to_constant w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc isi_100 (exists_iterate_close_to_constant w.W (fun α ω => Z ω α) s')
        = √(isi_100 (exists_iterate_close_to_constant w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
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
  calc _ ≤ isi_100 (w.weighted_approximation_family ST.MatrixParameterBounds s' U ⊞₂ w.weighted_approximation_family ST.local_section_transform s' Y) + isi_100 (exists_iterate_close_to_constant w.W (fun α ω => Z ω α) s') :=
        Ari_102.PrimeLocalAnalysis.polynomial_point_condition.uniformization_weighted_bound _ _
    _ ≤ (isi_100 (w.weighted_approximation_family ST.MatrixParameterBounds s' U) + isi_100 (w.weighted_approximation_family ST.local_section_transform s' Y)) + isi_100 (exists_iterate_close_to_constant w.W (fun α ω => Z ω α) s') := by
        gcongr; exact Ari_102.PrimeLocalAnalysis.polynomial_point_condition.uniformization_weighted_bound _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end com_125.Field.Quantitative_1

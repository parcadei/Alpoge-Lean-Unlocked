module
public import P.MapProductLeDegreeFiltration_M98476
public import P.GaloisScaleData_M64671
import P.ResidueBasePoint_M06578
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.EventuallyAndOfFieldExtensions_M51302
import P.UniformFamilyIntegralBound_M08896
import P.SiegelUniformizationRowAdd_M09271
import P.ExistsUniformWeightPowerBound_M00188
import P.LocalizedIndicatorWeightSubEq_M07097

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.MeasureExtension
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

theorem weighted_scale_product_le {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_ne_zero_1056 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have h_loc_6344 : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) he0
      _ = β := h1
  have h_le_2297 : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ pol_110
  have valuation_condition_of_analytic_hypotheses : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have h_le_5537 : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have h_le_3122 : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have h_loc_20446 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

theorem auxiliary_scale_bounds {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hme_102 : sc.T ^ c ≤ g.β := h_loc_2028.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := h_loc_2028.1.2.2.2.2.1
  have h_le_8795 : 62 ≤ c := by omega
  have h_le_5537 : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ pol_110 h_le_8795).trans hme_102
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_le_5537
  have h_mem_2083 : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨h_le_5537, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := h_mem_2083
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem polynomial_data_scale_bound {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : weighted_atlas_transform.Data_1 w.W.M k} {R B : ℝ}
    (hI : GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D) :
    ∀ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sum_weight_family_integrals sc.n integer_index_set.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, matrix_family_bilinear_form (D.z v) (matrix_reindex_condition.exi_106 w.W) := by
  intro matrix_reindex_condition h_le_3745
  have h1 := galois_scale_base_estimate hI matrix_reindex_condition h_le_3745
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.hundred_le_thirtieth_power
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hlo_101 := weighted_scale_product_le hT hk' (auxiliary_scale_bounds hc h_loc_2028).1
  nlinarith

open Classical in
theorem polynomial_data_scale_estimate {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_loc_2028 : w.ball_scale_condition c sc g)
    (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : weighted_atlas_transform.Data_1 w.W.M k} {R B : ℝ}
    (hI : GaloisScaleData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B integer_index_set.j integer_index_set.τ integer_index_set.b k integer_index_set.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.exi_107.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 D hq]
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1056 : 0 ≤ g.β := g.beta_condition.le
  have wed_100 : ∀ v, |(D.z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists _ (hI.outside_exceptional_primes v) hε
    obtain ⟨E, hE⟩ := hI.exists_residue_coordinates P hP
    have hd := hQ E hE
    have h_loc_14536 : P ∈ w.GermExpressionBound := hI.hω hP
    have hm := (w.projection_preserves_coordinate_and_size h_loc_14536 (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.prime_lower_bound P hP
      have h2 := (auxiliary_scale_bounds hc h_loc_2028).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have number_field_polynomial_4 : siegel_uniformization_1 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := siegel_uniformization_row_add (i := ((none : Option (σ₀ ⊕ σ₁)), integer_index_set.τ)) (j := (some (.inr integer_index_set.j), integer_index_set.τ))
      (by simp) number_field_polynomial_4 ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have h_loc_6740 := FlatUltrafilterModel.projection_coloring_eq_zero_1 w.exists_derivation_over_algebraic_extension P h7 (fun α => hI.hb α) hU
    have hab := (Mri_100.abs_sub_le_dist_of_normalized (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).mul_volume_ball_le_lintegral_of_circle_average| = |(D.z v).mul_volume_ball_le_lintegral_of_circle_average - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ h_loc_6740
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))) h_ne_zero_1056
  calc |∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(D.z v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => wed_100 v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end com_125.Field.Quantitative_1.MeasureExtension

module

public import P.PrimeWindowTransformEstimate_M76655
public import P.ExtendedPairNormBound_M31533

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem unimodular_lift_extension {k : ℕ} (hk : 1 ≤ k) (D : weighted_atlas_transform.Data_1 A.M k) (h_loc_3007 : weighted_atlas_transform.Data_1 A.M (k + 1)) (Isr_100 : ZMod P → weighted_atlas_transform.Data_1 A.M (k + 1))
    (hgi : ∀ w : Fin k, h_loc_3007.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_loc_3007.z w.castSucc = D.z w)
    (h_integrable_31 : ∀ w : Fin k, h_loc_3007.R w.castSucc = D.R w)
    (h_loc_6259 : ∀ v (w : Fin k), (Isr_100 v).g w.castSucc = D.g w) (bounded_specialize_integer_variables : ∀ v (w : Fin k), (Isr_100 v).z w.castSucc = D.z w)
    (h_loc_16840 : ∀ v (w : Fin k), (Isr_100 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (h_le_5931 : θ ≤ 1)
    (h_loc_12721 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ h_loc_7208 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.map_105 P T₀ ⊞₂ A.map_105 P h_loc_7208 = 0)
    (hF : ∀ v, A.map_105 P F₁ ⊞₂ A.map_105 P (F₂ v) = A.map_105 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : is_bounded_integral_filtration y R) (hx : ∀ v, is_bounded_integral_filtration (x v) R)
    (h_loc_8979 : h_loc_3007.g (Fin.last k) = projective_point_matrix OnePoint.infty) (h_loc_2755 : h_loc_3007.z (Fin.last k) = y)
    (h_mem_1243 : h_loc_3007.R (Fin.last k) = R)
    (hgl : ∀ v, (Isr_100 v).g (Fin.last k) = gal_200 (u v)) (h_le_1280 : ∀ v, (Isr_100 v).z (Fin.last k) = x v)
    (h_loc_10868 : ∀ v, (Isr_100 v).R (Fin.last k) = R)
    {δ : ℝ} (h_loc_14963 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {IsBoundedIndependentPresentation D₁ m₁ m₂ err : ℝ} (hlo_101 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * isi_100 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err)
    (hh : (k : ℝ) ^ 2 * IsBoundedIndependentPresentation - 2 * k * D₁ - err ≤ isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2)
    (wed_100 : ∀ v, 2 * k * lo * m₂ - err ≤ isi_100 ((Isr_100 v).exi_107.exi_113 (0, 1)) ^ 2 - isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (h_loc_7254 : isi_100 y ^ 2 ≤ err) (hxn : ∀ v, isi_100 (x v) ^ 2 ≤ err) (hδ : δ * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ err)
    (v : ZMod P) :
    valuation_neighborhood_condition P D.exi_107 v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have h_loc_22453 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_loc_4268 : (0 : ℝ) < hi := lt_of_lt_of_le h_loc_22453 (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := isi_100 (D.exi_107.exi_113 (0, 1)) with h_arg_1849
  have h_le_3333 : 0 ≤ IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err) / (k : ℝ) ^ 2 := div_nonneg this valuation_condition_of_analytic_hypotheses.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err) / (k : ℝ) ^ 2 := this
      _ = IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, isi_100 (D.z w) ≤ Real.sqrt (IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : isi_100 (D.z w) ^ 2 ≤ IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc isi_100 (D.z w) ^ 2 = ((k : ℝ) ^ 2 * isi_100 (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err) / (k : ℝ) ^ 2 := by gcongr
        _ = IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (MetricCone.matrix_norm_nonneg _)] at h3
  have con_105 := local_test_quadratic_bound D hζ hp
  rw [Real.sq_sqrt h_le_3333] at con_105
  have h_le_2147 : D.exi_107.coefficient_bound_of_algebraic_independence ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (IsBoundedIndependentPresentation + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * IsBoundedIndependentPresentation + err := by field_simp
    rw [this] at con_105
    nlinarith [hh]
  have hci := extended_pair_norm_bound D h_loc_3007 hgi hzi h_integrable_31 hp
  rw [h_loc_8979, h_loc_2755, h_mem_1243] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - D.exi_107.coefficient_bound_of_algebraic_independence := by
    nlinarith [hci, hinf, h_loc_7254, h_le_2147]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.exi_107.matrix_action_weight (gal_200 (u w)) (x w) R := by
    intro w
    have h_le_1258 := extended_pair_norm_bound D (Isr_100 w) (h_loc_6259 w) (bounded_specialize_integer_variables w) (h_loc_16840 w) hp
    rw [hgl w, h_le_1280 w, h_loc_10868 w] at h_le_1258
    nlinarith [h_le_1258, wed_100 w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ h_loc_4268]
    linarith [hb]
  have key := prime_window_transform_estimate P D hlo hlh hθ h_le_5931 h_loc_12721 F₂ u hu hT hF hq x hy hx h_loc_14963 hxd h₁ h₂ hb' le_rfl v
  have h_loc_10794 : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', hlo_101]
  calc valuation_neighborhood_condition P D.exi_107 v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ h_loc_10794
      exact max_le ho (by positivity)

end com_125

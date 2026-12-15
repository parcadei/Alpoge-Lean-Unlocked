module
public import P.BaseChangeCompatibility_M95510
public import P.ExistsRatOfHeightBound_M88502
public import P.UniformBoundOfGeneratedAlgebra_M14995
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.MapToResidueFieldSmul_M56492

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem residue_error_smul_1 (w : FlatUltrafilterModel L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P (c • y) = c • w.dist_le_of_rare_residue_error P y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  split_ifs with hP
  · exact GradedCoefficientSystem.map_to_residue_field_smul_2 _ c y
  · simp

private theorem scale_sq_lower_bounds {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have h_loc_15699 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_loc_18377 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have abv_100 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢
    linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_5658 : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  refine ⟨continuous_matrix_eq, by linarith, by linarith, by linarith⟩

private theorem log_scale_polynomial_bounds {S c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have hlo_200 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have level_ne_one : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have analytic_condition_12 : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith [mul_le_mul_of_nonneg_left analytic_condition_12 hc0]⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have h_le_6587 : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h_le_6587]

private theorem rational_residue_approximation (w : FlatUltrafilterModel L) {a : w.W.M.F} {R h_loc_6597 S δ : ℝ} (ha : w.IsRat a R h_loc_6597) (hR : 0 ≤ R)
    (h_ne_zero_85 : 0 ≤ h_loc_6597) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (wed_100 : ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * h_loc_6597) ∧ ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc h_ne_zero_85),
    fun P hP => ?_⟩
  rw [residue_error_smul_1, MetricCone.dist_smul_smul]
  exact mul_le_mul hc (wed_100 P hP) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem sum_step_eq_finset_sup (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {Q δ : ℝ} (hQ : 100 ≤ Q) (h_loc_16318 : w.extension_set_of_finset ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {admissible_parameter_pair h_loc_12532 Int_101 block_fractional_action : ℝ} (h_le_7125 : admissible_parameter_pair ≤ Q)
    (hRb : h_loc_12532 ≤ Q) (hBc : Int_101 ≤ Q) (h_loc_7283 : block_fractional_action ≤ Q) (hc : w.IsRat c admissible_parameter_pair Int_101) (hb : w.IsRat b h_loc_12532 block_fractional_action)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.hol_101 ε fun P => dist (w.dist_le_of_rare_residue_error P c) (t P) ≤ e) (hbu : ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (admissible_parameter_pair + h_loc_12532 + δ) (Int_101 + block_fractional_action + 10 * w.extension_set_of_finset * (admissible_parameter_pair + h_loc_12532 + 1) * Real.log Q) ∧
      ω.hol_101 (ε + δ) fun P => dist (w.dist_le_of_rare_residue_error P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := uniform_bound_of_generated_algebra w ω hω hQ h_loc_16318 hδ hδ₁ h_le_7125 hRb hBc h_loc_7283 hΛ hc hb
  refine ⟨c', hc', indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hct hm) le_rfl fun P hP h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P c) (w.dist_le_of_rare_residue_error P b) (t P) (u P)
  have h4 := dist_triangle (w.dist_le_of_rare_residue_error P c') (w.dist_le_of_rare_residue_error P c ⊞₂ w.dist_le_of_rare_residue_error P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

private theorem cubic_error_bound {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (h_lt_325 : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (prime_measure_eq_4 : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have root_relations : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right prime_measure_eq_4 (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have h_le_3843 : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX h_lt_325).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have hlo_156 : 10 * c * ((R + 240 * S ^ 3 + 1) * L) ≤ 10 * c * (992 * S ^ 3 * (2 * S)) :=
    mul_le_mul_of_nonneg_left h_le_3843 (by positivity)
  have exists_mvpolynomial_of_bivariate : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    have : S ^ 3 * S = S ^ 4 := by ring
    have h_loc_19667 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcp := mul_le_mul_of_nonneg_left exists_mvpolynomial_of_bivariate hc0
  have e1 : 10 * c * (R + 240 * S ^ 3 + 1) * L = 10 * c * ((R + 240 * S ^ 3 + 1) * L) := by ring
  rw [e1]
  nlinarith

private theorem specialization_of_radial_contraction (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {S G B k : ℝ} (hS : 100 ≤ S)
    (h_mem_621 : w.extension_set_of_finset ≤ S) (rational_field_compatibility : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (exh_100 : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (prime_measure_eq_4 : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.extension_set_of_finset) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.extension_set_of_finset * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.hol_101 ε fun P => dist (w.dist_le_of_rare_residue_error P c) (t P) ≤ e) (hbu : ∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.extension_set_of_finset) * S ^ 4) ∧
      ω.hol_101 (ε + S⁻¹ ^ 10) fun P => dist (w.dist_le_of_rare_residue_error P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨continuous_matrix_eq, h_arg_12864, h_arg_6572, h_lt_646⟩ := scale_sq_lower_bounds hS rational_field_compatibility
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.extension_set_of_finset := by have := w.radial_contraction.hundred; linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have root_relations : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have h_le_8136 : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have h_loc_16318 : w.extension_set_of_finset ≤ G ^ 2 := by linarith
  have h_le_1994 : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have hlo_156 : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans rational_field_compatibility) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) hlo_156
  have h_le_8163 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      _ ≤ ω.Λ := hΛ
  have h_lt_325 : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have h_loc_12091 : (0 : ℝ) ≤ S ^ 3 := by positivity
  have integral_polynomial_data_1 : (0 : ℝ) ≤ S ^ 4 := by positivity
  have h_le_5048 : w.extension_set_of_finset * S ^ 4 ≤ S ^ 5 := by
    have : S ^ 5 = S * S ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_mem_621 integral_polynomial_data_1
  have matrix_comparison_of_local_data : k * (10 ^ 5 * w.extension_set_of_finset) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.extension_set_of_finset) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 : k * (w.extension_set_of_finset * S ^ 4) ≤ 3 * S ^ 5 :=
        (mul_le_mul_of_nonneg_left h_le_5048 hk).trans (mul_le_mul_of_nonneg_right prime_measure_eq_4 (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.extension_set_of_finset * S ^ 4 := by positivity
      nlinarith
  have h_le_7125 : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right prime_measure_eq_4 h_loc_12091]
  have hBc : B + k * (10 ^ 5 * w.extension_set_of_finset) * S ^ 4 ≤ G ^ 2 := by
    have h5 : 0 ≤ S ^ 5 := by positivity
    rcases matrix_comparison_of_local_data with h | h <;> nlinarith
  have h_loc_7283 : 2 * w.extension_set_of_finset * S ^ 2 ≤ G ^ 2 := by
    have : w.extension_set_of_finset * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right h_mem_621 (by positivity)
    have e : S * S ^ 2 = S ^ 3 := by ring
    linarith
  obtain ⟨c', hc', hm⟩ :=
    sum_step_eq_finset_sup w ω hω hQ h_loc_16318 h_le_1994 hδ1 h_le_8163 h_le_7125 (by linarith) hBc h_loc_7283 hc hb hct hbu
  obtain ⟨h1, h2⟩ := cubic_error_bound (B := B) (c := w.extension_set_of_finset) hS h_lt_325 hL hδ1 prime_measure_eq_4 hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

private theorem auxiliary_exponential_bounds {S c : ℝ} (hS : 100 ≤ S) (h_mem_621 : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have h_le_6521 : S ^ 5 ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_ne_zero_275 : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h_le_8244 : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have h_le_5048 : c * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right h_mem_621 (by positivity)
    have integral_polynomial_hypothesis_of_aux_conditions : S * S ^ 4 = S ^ 5 := by ring
    have : S ^ 30 = S ^ 5 * S ^ 25 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 5)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [h_ne_zero_275, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem FlatUltrafilterModel.local_approximation_of_regular_scale (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : characteristic_locus → Γ} {X' : characteristic_locus → Γ'}
    (int_109 : Loc Z) (hX' : Loc X') (h_mem_1333 : H Z ≤ S ^ 2) (h_cont_93 : H X' ≤ S ^ 2) {I I' : Finset prime_measure_index}
    (hI : H (fin_110 I) ≤ S ^ 2) (hI' : H (fin_110 I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.hol_101 (S⁻¹ ^ 9) fun P =>
      dist (w.dist_le_of_rare_residue_error P y) ((((w.dist_le_of_rare_residue_error P y₀ ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂
        T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨⟨hS, h_loc_22808, h_le_7296, hΛ⟩, hω, h_le_4032⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_7788 := w.radial_contraction.hundred
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  have h_mem_621 : w.extension_set_of_finset ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_4032
  have rational_field_compatibility : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_loc_22808
  obtain ⟨hr0, hr, log_height_linear_family, hh⟩ := log_scale_polynomial_bounds hS hc0
  have prime_bound_le : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset prime_measure_index, H (fin_110 J) ≤ S ^ 2 → isi_100 (finite_coordinate_element w.W J) ≤ S := fun J blo_104 => by
    have h := (finite_coordinate_integrable_and_norm_sq (W := w.W) J).2
    nlinarith [matrix_norm_nonneg (finite_coordinate_element w.W J)]
  obtain ⟨a1, harnack_imaginary_part, -, hv1⟩ := exists_rat_of_height_bound w hX' hS1 prime_bound_le hδ1 h_cont_93
  obtain ⟨a2, polynomial_differentiation, -, polynomial_span_condition_holds⟩ := exists_rat_of_height_bound w int_109 hS1 prime_bound_le hδ1 h_mem_1333
  obtain ⟨a3, analytic_germ_condition_holds, -, h_le_6051⟩ := exists_rat_approximation w I hS1 prime_bound_le hδ1 (hn I hI)
  obtain ⟨le_one_sub_inv_mul, ha4, -, h_le_755⟩ := exists_rat_approximation w I' hS1 prime_bound_le hδ1 (hn I' hI')
  obtain ⟨hb1, h_arg_12839⟩ := rational_residue_approximation w harnack_imaginary_part hr0 log_height_linear_family hv1 hθ
  obtain ⟨hb2, h_arg_7855⟩ := rational_residue_approximation w polynomial_differentiation hr0 log_height_linear_family polynomial_span_condition_holds hT
  obtain ⟨h_mem_2364, h_arg_12903⟩ := rational_residue_approximation w analytic_germ_condition_holds hr0 log_height_linear_family h_le_6051 hT
  obtain ⟨h_loc_15306, h_arg_3274⟩ := rational_residue_approximation w ha4 hr0 log_height_linear_family h_le_755 hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.extension_set_of_finset) * S ^ 4) :=
    hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.hol_101 0 fun P => dist (w.dist_le_of_rare_residue_error P y₀) (w.dist_le_of_rare_residue_error P y₀) ≤ 0 :=
    indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := specialization_of_radial_contraction w ω hω hS h_mem_621 rational_field_compatibility hB h_le_7296 hΛ (by norm_num) hy (hb1.mono hr hh) m0 h_arg_12839
  obtain ⟨c2, nor_101, dot_product_singleton_words⟩ :=
    specialization_of_radial_contraction w ω hω hS h_mem_621 rational_field_compatibility hB h_le_7296 hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 h_arg_7855
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3, ad_cube_apply_eq_ad_apply⟩ :=
    specialization_of_radial_contraction w ω hω hS h_mem_621 rational_field_compatibility hB h_le_7296 hΛ (by norm_num) nor_101 (h_mem_2364.mono hr hh) dot_product_singleton_words h_arg_12903
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110, number_field_polynomial_data_2⟩ :=
    specialization_of_radial_contraction w ω hω hS h_mem_621 rational_field_compatibility hB h_le_7296 hΛ (by norm_num) hc3 (h_loc_15306.mono hr hh) ad_cube_apply_eq_ad_apply h_arg_3274
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := auxiliary_exponential_bounds hS h_mem_621
  refine ⟨integer_ring_criterion_of_saturation, hlo_110.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact indexed_polynomial_family_parameter_condition.hol_101.mono ω number_field_polynomial_data_2 (by linarith) fun P _ h => h.trans (by linarith)

end com_125.Field.Quantitative_1

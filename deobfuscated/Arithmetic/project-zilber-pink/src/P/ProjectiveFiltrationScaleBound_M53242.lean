module
public import P.MeasureMapDifferenceBound_M10757
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundedFiltrationResidue_M22073
public import P.TendstoSingleDepthWeight_M75561
public import P.ShiftedStepApply_M38925
public import P.DerivationComplementOfBracket_M78807
public import P.IntegrableAndPairingEqIntegral_M76341
public import P.TendstoBilinearForm_M31527

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem scaled_filtration_integrable {K : Type} [Field K] {M : Fin_101.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_bounded_integral_filtration (scale_element z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [shifted_step_apply, shifted_step_apply, Int.ceil_intCast]
  · rw [shifted_step_apply]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [shifted_step_apply]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem interval_integrable_scaled_weight {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.estimate_of_single_depth_weight G (scale_element z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, wed_100⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • projective_point_matrix v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [projective_point_matrix, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [projective_point_matrix]
      field_simp
  have h_loc_17015 : (projective_point_matrix v).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have e : (fun θ => 𝔟.estimate_of_single_depth_weight G (scale_element z θ)) = fun θ => 𝔟.estimate_of_single_depth_weight (projective_point_matrix v) (PolynomialIntegration_1.scale_element θ z) := by
    funext θ
    exact SaturatedSiegelFamilyData.estimate_invariant h_loc_17015 𝔟 hG wed_100 _
  rw [e]
  exact PolynomialIntegration_1.interval_integrable_scaled_depth_weight_1 𝔟 v z

theorem det_map_eq_one {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem map_scale_element (z : M.F) (θ : ℝ) : Z.map_105 (scale_element z θ) = scale_element (Z.map_105 z) θ := by
  apply Mri_100.ext
  funext a
  rw [map_to_residue_field_step, shifted_step_apply, shifted_step_apply, map_to_residue_field_step]

theorem bounded_filtration_step_estimate {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.estimate_of_single_depth_weight (toF g) z ≤ (Z.restrict_model 𝔟).estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z) + Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
  have h_loc_10630 := det_map_eq_one (𝔽 := 𝔽) hg
  have hdx : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hi1 := interval_integrable_scaled_weight 𝔟 h_loc_10630 z
  have norm_inv_two_mul_i_le_one := interval_integrable_scaled_weight (Z.restrict_model 𝔟) hdx (Z.map_105 z)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.estimate_of_single_depth_weight (toF g) (scale_element z θ) ≤
      (Z.restrict_model 𝔟).estimate_of_single_depth_weight (projective_point_matrix x) (scale_element (Z.map_105 z) θ) + Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
    intro θ hθ
    have hz := scaled_filtration_integrable hlo hhi hθ
    have hz' := Z.bounded_filtration_residue hz
    rw [Z.map_scale_element] at hz'
    have hs := Z.matrix_action_weight_bound h hg hgx hz hq
    rw [Z.map_scale_element] at hs
    rw [SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration h_loc_10630 𝔟 hz, SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration hdx (Z.restrict_model 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (norm_inv_two_mul_i_le_one.add intervalIntegrable_const) exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [intervalIntegral.integral_add norm_inv_two_mul_i_le_one intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [SaturatedSiegelFamilyData.depth_weight_eq_interval_integral h_loc_10630 𝔟 z, SaturatedSiegelFamilyData.depth_weight_eq_interval_integral hdx (Z.restrict_model 𝔟) (Z.map_105 z)]
  simpa using hmono

theorem projective_filtration_scale_bound (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.estimate_of_single_depth_weight (toF g) z ≤ (Z.restrict_fixed_pair c).estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z) + Z.valuation_neighborhood_condition c x q := by
  have h_loc_10630 := det_map_eq_one (𝔽 := 𝔽) hg
  have hdx : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).estimate_of_single_depth_weight (toF g) z - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.estimate_of_single_depth_weight (toF g) z)
      (by rw [SaturatedSiegelFamilyData.residual_bilinear_identity h_loc_10630, MeasureDifferentiation.bilinear_bot_left])
      (by rw [SaturatedSiegelFamilyData.residual_bilinear_identity h_loc_10630, Mri_100.pairing_top_eq])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.restrict_fixed_pair c).step a).estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z) - if a < 0 then (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 (Z.restrict_fixed_pair c) (fun 𝔟 => 𝔟.estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z))
      (by rw [SaturatedSiegelFamilyData.residual_bilinear_identity hdx, MeasureDifferentiation.bilinear_bot_left])
      (by rw [SaturatedSiegelFamilyData.residual_bilinear_identity hdx, Mri_100.pairing_top_eq])
  have hO := Z.integrable_step_valuation c x q
  have hm : (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := (Z.residue_map_preserves_invariants z).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ((c.step a).estimate_of_single_depth_weight (toF g) z - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
      (((Z.restrict_fixed_pair c).step a).estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z) - if a < 0 then (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average else 0) +
        Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q := by
    intro a
    have hs := Z.bounded_filtration_step_estimate (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.restrict_fixed_pair c).step a = Z.restrict_model (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.estimate_of_single_depth_weight (toF g) z = ∫ a, ((c.step a).estimate_of_single_depth_weight (toF g) z - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) := rfl
    _ ≤ ∫ a, ((((Z.restrict_fixed_pair c).step a).estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z) -
          if a < 0 then (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average else 0) + Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = (Z.restrict_fixed_pair c).estimate_of_single_depth_weight (projective_point_matrix x) (Z.map_105 z) + Z.valuation_neighborhood_condition c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end GradedCoefficientSystem

end com_125.Field

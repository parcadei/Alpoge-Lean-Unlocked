module
public import P.ProjectiveFiltrationScaleBound_M53242
public import P.ThetaLevelEq_M18766
public import P.ArithmeticCompatibilityOfThreeComparis_M91655
import P.ScaledFiltrationErrorLeOne_M67438
import P.ResidueMapPreservesInvariants_M93060
import P.MapToResidueFieldSmul_M56492
import P.MatrixReductionOfAuxiliaryBounds_M99299
import P.EstimateAddLimitLeTranslate_M74262

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem matrix_coordinate_pair_ne_zero_1 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    matrix_coordinate_pair g ≠ 0 := by
  intro h0
  simp only [matrix_coordinate_pair, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem matrix_coordinate_criterion {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x)
    (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.map_105 ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair (toF g)))) ((k : ℝ≥0)⁻¹ • Z.residue_pair_value_2 D.exi_107 (matrix_coordinate_pair (projective_point_matrix x))) ^ 2 ≤
      2 * Z.valuation_neighborhood_condition D.exi_107 x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have h_loc_10630 : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hp0 : matrix_coordinate_pair (toF (𝔽 := 𝔽) g) ≠ 0 := matrix_coordinate_pair_ne_zero_1 h_loc_10630
  have tan_101 : matrix_coordinate_pair (projective_point_matrix x) ≠ 0 := matrix_coordinate_pair_ne_zero_1 hd
  set H := D.exi_107.exi_113 (matrix_coordinate_pair (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.residue_pair_value_2 D.exi_107 (matrix_coordinate_pair (projective_point_matrix x)) with hF
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have matrix_comparison_of_local_data : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_loc_635 : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero matrix_comparison_of_local_data
  have h1 := estimate_single_depth_ge D hk h_loc_10630 hoff (k : ℝ≥0) (by push_cast; linarith) matrix_comparison_of_local_data D.exi_107
  have outside_exceptional_primes := D.integral_filtration_at_infty hp0
  have h_loc_4634 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R₀ := by exact_mod_cast valuation_bound_le_mul D hR
  have valuation_condition_of_analytic_hypotheses : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [Mri_100.smul_step_bounds h_loc_635]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← outside_exceptional_primes.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← outside_exceptional_primes.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.projective_filtration_scale_bound D.exi_107 hg hgx hlo hhi (q := q) (by omega)
  have h3 := FixedPairDecomposition.depth_weight_le_pairing hd (Z.restrict_fixed_pair D.exi_107) (Z.map_105 ((k : ℝ≥0)⁻¹ • H))
  have h_monic_44 : (Z.restrict_fixed_pair D.exi_107).exi_113 (matrix_coordinate_pair (projective_point_matrix x)) = F := rfl
  rw [h_monic_44] at h3
  have h_loc_12061 : D.exi_107.polynomial_measure_constant D.exi_107 = isi_100 H ^ 2 := FixedPairDecomposition.invariant_eq_square D.exi_107 hp0
  have h_loc_12245 : isi_100 F ^ 2 = isi_100 H ^ 2 := by
    rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, hF, Z.theta_level_eq_1 D.exi_107 tan_101 hp0]
  have hny : isi_100 (Z.map_105 ((k : ℝ≥0)⁻¹ • H)) = isi_100 ((k : ℝ≥0)⁻¹ • H) := (Z.residue_map_preserves_invariants _).2
  rw [MetricCone.dist_sq_eq_symm_integral, hny, gauss_valuation_smul, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]
  rw [h_loc_12061] at h1
  set y := Z.map_105 ((k : ℝ≥0)⁻¹ • H)
  have h_cont_126 : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [h_cont_126]
  have h_loc_16273 : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [h_loc_16273] at h1
  have hip : isi_100 H ^ 2 / k - Z.valuation_neighborhood_condition D.exi_107 x q ≤ matrix_family_bilinear_form y F := by linarith
  have h_le_515 : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ h_lt_380.ne'
  have key : ((k : ℝ)⁻¹ * isi_100 H) ^ 2 + ((k : ℝ)⁻¹ * isi_100 F) ^ 2 - 2 * ((k : ℝ)⁻¹ * matrix_family_bilinear_form y F) =
      (k : ℝ)⁻¹ * (2 * (isi_100 H ^ 2 / k - matrix_family_bilinear_form y F)) := by
    rw [mul_pow, mul_pow, h_loc_12245]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 h_lt_380
  calc (k : ℝ)⁻¹ * (2 * (isi_100 H ^ 2 / k - matrix_family_bilinear_form y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.valuation_neighborhood_condition D.exi_107 x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.valuation_neighborhood_condition D.exi_107 x q / k := by field_simp

end GradedCoefficientSystem

end com_125.Field

module
public import P.BoundedFiltrationResidueDistance_M47964
import P.MatrixReductionOfAuxiliaryBounds_M99299
import P.EstimateAddLimitLeTranslate_M74262
import P.LocalizedIndicatorWeightSubEq_M07097
import P.SmulEqLeftMulMatrix_M44585
import P.MatrixFamilyPairingComm_M50574

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem TranscendentalParameter.dist_sq_pairing_formula {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {N : Fin_101.{0} K} (ξ : TranscendentalParameter Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.exi_113 x) Φ ^ 2 ≤ isi_100 Φ ^ 2 + isi_100 ξ ^ 2 - 2 * TranscendentalParameter.estimate_of_single_depth_weight x (a₀ • Φ) ξ / a₀ := by
  have h1 := TranscendentalParameter.depth_weight_le_pairing (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [MetricCone.bilinear_form_smul_left] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : TranscendentalParameter.estimate_of_single_depth_weight x (a₀ • Φ) ξ / a₀ ≤ matrix_family_bilinear_form Φ (ξ.exi_113 x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [MetricCone.dist_sq_eq_symm_integral, TranscendentalParameter.integrality_invariant_under_modification_1, MetricCone.matrix_family_pairing_comm (ξ.exi_113 x) Φ, mul_div_assoc]
  linarith

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem projective_matrix_polynomial_criterion {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x)
    (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.valuation_neighborhood_condition D.exi_107 x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.map_105 ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107)) / ((k : ℝ) * a₀ ^ 2) ≤
      TranscendentalParameter.estimate_of_single_depth_weight x (t • Φ) (Z.scaled_filtration_equivariant_le D.exi_107 k a₀) := by
  have val_151 : 1 ≤ k := by omega
  have matrix_comparison_of_local_data : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have dif_105 : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := estimate_single_depth_ge D hk dif_105 hoff (k : ℝ≥0) (by push_cast; linarith) matrix_comparison_of_local_data D.exi_107
  rw [FixedPairDecomposition.invariant_eq_square (c := D.exi_107) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.integral_filtration_at_infty hoff.1
  have h_loc_4634 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R₀ := by
    have : D.arithmetic_compatibility_of_three_comparisons ≤ k * R₀ := by
      unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero matrix_comparison_of_local_data
  have hlo : ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [Mri_100.smul_step_bounds hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [Mri_100.smul_step_bounds hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast val_151
    nlinarith
  have h_loc_10644 := Z.bounded_filtration_point_estimate D.exi_107 hg hgx hlo hhi (q := q) (by omega)
  have hlip := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := Z.transcendental_parameter_1 D.exi_107) (s := x)
    (z := Z.map_105 ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair (toF g)))) (z' := a₀ • Φ)
  have hn := MetricCone.matrix_norm_nonneg (Z.transcendental_parameter_1 D.exi_107)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107) ≤
      TranscendentalParameter.estimate_of_single_depth_weight x (a₀ • Φ) (Z.transcendental_parameter_1 D.exi_107) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have exc_101 : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst exc_101
    rw [MetricCone.nnreal_zero_smul, TranscendentalParameter.estimate_zero]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have h_loc_17783 : Had_100.exists_iterate_stable_prime_subset (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [MetricCone.ContinuousWeights.zero_iterate_eq_smul _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have h_loc_21646 := TranscendentalParameter.depth_weight_measure_condition (ξ := Z.scaled_filtration_equivariant_le D.exi_107 k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at h_loc_21646
    rw [h_loc_17783, TranscendentalParameter.estimate_zero, mul_zero, zero_add, Z.single_depth_weight_bound] at h_loc_21646
    have h_lt_54 : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [h_lt_54] at h_loc_21646
    have hka : (0 : ℝ) < k * a₀ := mul_pos h_loc_23798 ha'
    calc (t : ℝ) * (isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107)) / (k * a₀ ^ 2)
        = (t / a₀) * ((isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (TranscendentalParameter.estimate_of_single_depth_weight x (a₀ • Φ) (Z.transcendental_parameter_1 D.exi_107) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ TranscendentalParameter.estimate_of_single_depth_weight x (t • Φ) (Z.scaled_filtration_equivariant_le D.exi_107 k a₀) := h_loc_21646

theorem projective_matrix_lift_bound {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (prime_field_alg_closure P)}
    (hgx : g.map ι = projective_point_matrix x) (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.valuation_neighborhood_condition D.exi_107 x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.map_105 ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (matrix_coordinate_pair (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.scaled_filtration_equivariant_le D.exi_107 k a₀).exi_113 x) Φ ^ 2 ≤ isi_100 Φ ^ 2 + isi_100 (Z.scaled_filtration_equivariant_le D.exi_107 k a₀) ^ 2 -
      2 * ((isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.projective_matrix_polynomial_criterion D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := TranscendentalParameter.dist_sq_pairing_formula (Z.scaled_filtration_equivariant_le D.exi_107 k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107)) / ((k : ℝ) * a₀ ^ 2) ≤
      TranscendentalParameter.estimate_of_single_depth_weight x (a₀ • Φ) (Z.scaled_filtration_equivariant_le D.exi_107 k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (isi_100 (D.exi_107.exi_113 (matrix_coordinate_pair (toF g))) ^ 2 / k - Or - e₁ * isi_100 (Z.transcendental_parameter_1 D.exi_107)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end GradedCoefficientSystem

end com_125.Field

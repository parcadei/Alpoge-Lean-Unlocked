module
public import P.WeightedIncidenceOperator_M91876
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.IntegrableModelLevelStep_M24548
public import P.ScaledFiltrationErrorLeOne_M67438
public import P.NormalizeEqSelfOfZero_M27767

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem finite_exceptional_fiber_bound {k : ℕ} (D : Data_1 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : O}
    (hst : s ≠ t) (hP : s - t ∈ 𝔓) (ht : D.uniform_polynomial_criterion (algebraMap O 𝔽 t, 1)) :
    dist (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 t, 1)).exists_maximal_ideal_of_valuation))
        (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 s, 1)).exists_maximal_ideal_of_valuation)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.model_level_integral (D.exi_107.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : M.paired_integrals_eq_diagonal = 1 := B.pairing_singleton_eq_integral
  have hm' : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := B.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_ne_zero_246 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have mul_vec_mem_kernel : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero h_ne_zero_246
  have ht' : (algebraMap O 𝔽 t, (1 : 𝔽)) ≠ 0 := by simp
  have hs' : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hz : is_bounded_integral_filtration (filtration_eq_self_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.exi_107.exi_113 (algebraMap O 𝔽 t, 1))) (R₀ + 1) :=
    bounded_integral_filtration_of_element (R₀ + 1) _
  have htc := B.fixed_pair_integral_difference D.exi_107 hst hP hz
  rw [D.projection_weight_eq_sum_1 hs'] at htc
  have dif_105 : (toF (weighted_incidence_operator t) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [toF, weighted_incidence_operator, Matrix.det_fin_two]
  have h_loc_7251 : (-(toF (weighted_incidence_operator t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1, (toF (weighted_incidence_operator t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) =
      (algebraMap O 𝔽 t, (1 : 𝔽)) := by
    simp [toF, weighted_incidence_operator]
  have hoff : D.uniform_polynomial_criterion (-(toF (weighted_incidence_operator t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1,
      (toF (weighted_incidence_operator t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) := by rw [h_loc_7251]; exact ht
  have hct := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds hm D hk (toF (weighted_incidence_operator t)) dif_105 hoff (k : ℝ≥0) (by simp) h_ne_zero_246 _ (R₀ + 1) hz
  dsimp only at hct
  rw [h_loc_7251, ← D.fiber_value_eq_of_criterion ht] at hct
  have exists_log_height_bound_of_monic := maximal_ideal_valuation_le hm D ht'
  have h_loc_19963 := integral_of_nonzero_pairs hm D hs' ht'
  have outside_exceptional_primes := D.integral_filtration_at_infty ht'
  generalize D.exi_107.exi_113 (algebraMap O 𝔽 t, 1) = HeightAxioms at hz htc hct exists_log_height_bound_of_monic h_loc_19963 outside_exceptional_primes ⊢
  generalize D.exi_107.exi_113 (algebraMap O 𝔽 s, 1) = finite_place_sum at htc h_loc_19963 ⊢
  generalize h_arg_1171 : filtration_eq_self_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • HeightAxioms) = z at hz htc hct
  generalize h_arg_6165 : (∫ a, B.model_level_integral (D.exi_107.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := B.exists_alg_closed_valuation_extension with wed_100
  have h_ne_zero_544 : ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, Mri_100.filtration_invariant_eq_zero hm', mul_zero]
  have h_ne_zero_278 : ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, Mri_100.filtration_invariant_eq_zero hm', mul_zero]
  have hδ : dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) ≤ 1 := by
    rw [← maximal_ideal_projection_smul mul_vec_mem_kernel HeightAxioms, ← h_arg_1171]
    exact (Mri_100.dist_normalize_le_of_zero hm' _ _).trans (scaled_filtration_error_le_one hm (by omega) outside_exceptional_primes (valuation_bound_le_mul D hR))
  have prime_bound_le : 0 ≤ dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) := dist_nonneg
  have hr : isi_100 ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) * k = isi_100 HeightAxioms.exists_maximal_ideal_of_valuation := by
    rw [gauss_valuation_smul]; push_cast; field_simp
  have hrs : isi_100 ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) = isi_100 ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) := by
    rw [gauss_valuation_smul, gauss_valuation_smul, h_loc_19963]
  have hr0 : 0 ≤ isi_100 ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) := matrix_norm_nonneg _
  have hrR : isi_100 ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) ≤ R₀ := by
    have h2 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R₀ := by exact_mod_cast valuation_bound_le_mul D hR
    nlinarith
  generalize h_arg_5195 : isi_100 ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) = r at hr hrs hr0 hrR
  have exists_root_action_scalar : (k : ℝ) * r ^ 2 - dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) * ((k : ℝ) * r) - I ≤ v.b finite_place_sum (v.exists_fixed_tripotent_of_idempotent z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) n = (k : ℝ)⁻¹ * v.b finite_place_sum n := by
    intro n
    rw [← maximal_ideal_projection_smul mul_vec_mem_kernel finite_place_sum]
    show v.b (((k : ℝ≥0)⁻¹ • finite_place_sum).represents_ultralimit_scalar_action (-((k : ℝ≥0)⁻¹ • finite_place_sum).mul_volume_ball_le_lintegral_of_circle_average)) n = _
    rw [v.bound_smul]
    push_cast
    rfl
  have grading_compatibility_of_conjugation : r ^ 2 - dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) (v.exists_fixed_tripotent_of_idempotent z) := by
    rw [hb]
    have : r ^ 2 - dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left exists_root_action_scalar (inv_nonneg.2 h_lt_380.le)
  have h_loc_12225 : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent z) = 0 := (v.filtration_projection_properties z z).2.1
  have hvt : v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation)) = 0 := (v.filtration_projection_properties ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) 0).2.1
  have hν : dist (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation)) ≤ dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) := by
    have := (v.filtration_projection_properties z ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation)).1
    rwa [normalize_eq_self_of_zero h_ne_zero_544] at this
  have h_le_516 : v.b ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) (v.exists_fixed_tripotent_of_idempotent z) - v.b ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) (v.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation)) ≤
      r * dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) := by
    have h := pairing_lipschitz_on_zero_fiber v h_ne_zero_278 h_loc_12225 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) (v.exists_fixed_tripotent_of_idempotent z) - v.b ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) (v.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation))| :=
          le_abs_self _
      _ ≤ r * dist (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation)) := h
      _ ≤ r * dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) := mul_le_mul_of_nonneg_left hν hr0
  have h_mem_1470 := (v.pairing_le_and_dist_sq_le ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation) ((k : ℝ≥0)⁻¹ • finite_place_sum.exists_maximal_ideal_of_valuation)).2 _ hvt
  rw [v.dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero h_ne_zero_544, normalize_eq_self_of_zero h_ne_zero_278, hrs, h_arg_5195] at h_mem_1470
  have hδr : dist z.exists_maximal_ideal_of_valuation ((k : ℝ≥0)⁻¹ • HeightAxioms.exists_maximal_ideal_of_valuation) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [grading_compatibility_of_conjugation, h_le_516, h_mem_1470, hδr]

end PrimeIdealModel
end com_125.Field

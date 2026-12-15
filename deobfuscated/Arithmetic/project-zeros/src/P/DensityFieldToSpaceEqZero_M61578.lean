module

public import P.DisjointAverageNormDistBounds_M85473
public import P.NonemptyClosedConvexClosedBall_M13972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasureIndices
variable {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices)

theorem dist_field_to_space_le (u v : E.w.W.M.F) :
    dist (E.field_to_space u) (E.field_to_space v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).exists_maximal_ideal_of_valuation (E.A • v).exists_maximal_ideal_of_valuation ≤ dist (E.A • u) (E.A • v) :=
    Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _
  calc dist (E.field_to_space u) (E.field_to_space v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := dist_smul_smul _ _ _

theorem dist_field_image_le : dist F.x' (E.field_to_space F.p) ≤ (E.A : ℝ) * isi_100 F.FilteredCoefficientConditions := by
  refine (dist_field_to_space_le _ _).trans (le_of_eq ?_)
  rw [dist_comm, dist_add_right_1]

theorem dist_fixed_vector_le_scaled_dist (j : Fin F.M) : dist F.x' (F.exp_ad_of_small_fixed_vector j) ≤ (E.A : ℝ) * dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions := by
  refine (dist_field_to_space_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := dist_translate_scaled_sum F.p F.FilteredCoefficientConditions F.p (F.arithmetic_analytic_parametrization_base_change j)
  rw [dist_self, zero_add, dist_comm F.FilteredCoefficientConditions] at h
  exact h

theorem abs_pairing_sub_le_dist {n n' : E.S.X} (hn : E.S.compact_chart_density_gluing n = 0) (hn' : E.S.compact_chart_density_gluing n' = 0) :
    |(E.S.b F.Y n - E.S.b F.distinguished_filtration n) - (E.S.b F.Y n' - E.S.b F.distinguished_filtration n')| ≤ isi_100 F.distinguished_field_element_1 * dist n n' := by
  have h := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties F.Y F.distinguished_filtration).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.exists_maximal_ideal_of_valuation F.distinguished_filtration.exists_maximal_ideal_of_valuation ≤ isi_100 F.distinguished_field_element_1 := by
    refine (Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _).trans (le_of_eq ?_)
    rw [ArithmeticMeasureIndices.Y, binary_sum_comm, dist_comm, dist_add_right_1]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem density_field_to_space_eq_zero (u : E.w.W.M.F) : E.S.compact_chart_density_gluing (E.field_to_space u) = 0 :=
  (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (E.A • u) (E.A • u)).2.1

theorem mean_energy_nonneg : 0 ≤ F.measure_scale_1 := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem fixed_vector_approximation_bound {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions ≤ Real.sqrt (F.measure_scale_1 + δ))
    (h_loc_21451 : ∑ j, (E.S.b (F.arithmetic_analytic_parametrization_base_change j) F.disjoint_average_norm_dist_bounds - E.S.b F.FilteredCoefficientConditions F.disjoint_average_norm_dist_bounds) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.measure_scale_1 - ε ≤ E.S.b (F.arithmetic_analytic_parametrization_base_change j) (F.exp_ad_of_small_fixed_vector j) - E.S.b F.FilteredCoefficientConditions (F.exp_ad_of_small_fixed_vector j)) :
    dist F.disjoint_average_norm_dist_bounds F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X := ⟨E.S.exists_fixed_tripotent_of_idempotent 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.one_le_cast_add_one⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine Local_1.FiniteNonnegativeSum.place_chart_zero_estimate E.S.exists_alg_closed_valuation_extension hs F.arithmetic_analytic_parametrization_base_change F.FilteredCoefficientConditions F.exp_ad_of_small_fixed_vector
    (fun j _ => ⟨E.S.exists_alg_closed_valuation_extension.coordinate_mem_first_power _, density_field_to_space_eq_zero _⟩) F.mean_energy_nonneg hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact h_loc_21451) (fun j _ => hβ j) ⟨E.S.exists_alg_closed_valuation_extension.coordinate_mem_first_power _, density_field_to_space_eq_zero _⟩ (fun j _ => ?_)
  exact (F.dist_fixed_vector_le_scaled_dist j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem pairing_center_eq_inv_mul (n : E.S.X) : E.S.b F.FilteredCoefficientConditions n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.exists_alg_closed_valuation_extension.bound_smul ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [Mri_100.scalar_action_zero] at h
  simpa [ArithmeticMeasureIndices.FilteredCoefficientConditions] using h


end ArithmeticMeasureIndices

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end

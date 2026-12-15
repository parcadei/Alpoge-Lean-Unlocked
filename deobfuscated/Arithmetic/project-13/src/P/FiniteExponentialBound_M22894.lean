import P.ResidueMeasureCondition_M94441

open MeasureTheory
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition

theorem finite_exponential_bound_2 : char_zero_coordinate_data_mono := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem finite_bound_of_log_height (log_height_add_le_of_finrank_le : residue_measure_condition_1) : coordinate_data_update_pair := by
  intro σ _ _ Z z π h α γ eva_108 χ
  have key := log_height_add_le_of_finrank_le Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr eva_108.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v wed_100 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (wed_100 γ) (abs_nonneg _))
  have e1 : update_index_pair Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [update_index_pair]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem cyclic_measure_estimate : cyclic_measure_bound := by
  intro σ g g' Z
  rfl

theorem finite_measure_criterion (h1 : modular_measure_bound_1) (h2 : residue_distribution_hypothesis) (h3 : modular_measure_compatibility) (h4 : residue_measure_normalization) (h5 : uniform_polynomial_criterion_comp)
    (abv_100 : residue_measure_condition_12)
    (h7 : residue_measure_condition_1) (h_loc_9582 : residue_measure_condition_8) (h_loc_102 : residue_distribution_condition) (hlo_156 : residue_average_condition) (h_loc_5274 : residue_mass_condition_2)
    (h12 : residue_filtration_condition)
    (h13 : residue_action_condition_3) (h_le_3817 : residue_measure_bound) (h_lt_190 : residue_measure_concentration_1) (h_lt_382 : residue_bound_condition) (h_loc_7572 : modular_observable_transfer_add_error)
    (h_le_5742 : measure_filtration_condition)
    (h_loc_4145 : modular_measure_condition_2) (h_le_6587 : modular_observable_update_pair) (h21 : residue_family_condition_3) (h_loc_5346 : residue_integral_condition) (h23 : modular_distribution_condition) (h_loc_19667 : residue_comparison_condition_1)
    (h_loc_10886 : modular_measure_condition_1)
    (h_loc_12469 : residue_estimate_condition) (h_loc_8971 : residue_measure_approximation_1) : residue_measure_condition_3 :=
  ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, cyclic_measure_estimate, h_loc_5274, h12, h13, h_le_3817, h_lt_190, h_lt_382, h_loc_7572, h_le_5742,
      h_loc_4145, h_le_6587, h21, h_loc_5346, h23, h_loc_19667,
    h_loc_10886, h_loc_12469, finite_exponential_bound_2, finite_bound_of_log_height h7, h_loc_8971⟩

end w_arith.E

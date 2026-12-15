module
public import P.FirstDigitOne_M96947
public import P.LocalMeanSquareBound_M94726
public import P.ExistsChartForParameterFiber_M92508
public import P.FinitePolynomialSystemEstimate_M25480
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ResidueMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def projective_measure_element (D : CommonMeasureFamily W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => D.indicator_transform_at_six (com_125.mat_100 p (a i)) (projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)) ⊞₂
    prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (com_125.mat_100 p (c i)) (projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) v)

theorem measurable_bounded_of_family_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (i : ℕ) : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold com_125.mat_100
  by_cases h : μ ∈ ima_100 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : DerivationEmbeddingInvariance D)

theorem residue_comp_self {n : ℕ} (E : characteristic_locus → ZMod (p ^ n)) : dist_le_of_rare_residue_error p n ∘ E = E := by
  funext ω
  simp [dist_le_of_rare_residue_error, ZMod.natCast_zmod_val]

theorem bounded_sum_filtration_increments_1 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    bou_100 E (sum_filtration_increments S n a E) := by
  have h := (filtration_sum_descends S ha le_rfl hE).1
  rwa [residue_comp_self] at h

theorem square_corner_bounds_pair {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound (n + 1) a) (hc : nonnegative_function_family_bound (n + 1) c)
    {E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    PrimeLocalAnalysis.SquareCornerBounds (observable_family_value W (n + 1) ![E₁, E₂]) (projective_residue_weight S (n + 1) a c E₁ E₂ v) (projective_measure_element D (n + 1) a c E₁ E₂ v) := by
  have h_loc_22855 : siegel_uniformization_1 fun ω α => ![E₁, E₂] α ω := siegel_uniformization_1.uniform_pair_to_vector hE
  have hl := (uniformization_projective_transform (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.meromorphic_data
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => com_125.mat_100 p (a i), fun i => com_125.mat_100 p (c i)]
  let x : Fin 2 → W.M.F := ![sum_filtration_increments S (n + 1) a (projective_linear_combination E₁ E₂ v), sum_filtration_increments S (n + 1) c (projective_cases E₁ E₂ v)]
  have hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i) := by
    intro α i
    fin_cases α
    · exact measurable_bounded_of_family_bound ha i
    · exact measurable_bounded_of_family_bound hc i
  have hx : ∀ α, bou_100 (polynomial_expression_bound_map_of_monomials (projective_lift_matrix (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, projective_first_row_combination] using bounded_sum_filtration_increments_1 S ha hl.exists_level_three_translate
    · simpa [x, projective_second_row_cases] using bounded_sum_filtration_increments_1 S hc hl.snd
  have h_loc_19040 : ∀ α, PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (projective_lift_matrix (n + 1) v α) ![E₁, E₂])) (x α)
      (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (projective_lift_matrix (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, projective_first_row_combination] using local_mean_square_bound S ha hl.exists_level_three_translate
    · simpa [x, γ, projective_second_row_cases] using local_mean_square_bound S hc hl.snd
  have key := exists_chart_for_parameter_fiber h_loc_22855 (projective_lift_matrix (n + 1) v) (is_unit_projective_lift _ v) γ hγ x hx h_loc_19040 hp
  rw [PrimeIndexedMeasures.sum_eq_pair_add_sum_erase, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase] at key
  simpa [x, γ, projective_residue_weight, scaled_pair_sum, projective_measure_element, first_row_digit_eq_projective (Nat.succ_pos n),
    second_row_digit_cases (Nat.succ_pos n)] using key

end com_125.Cone.ResidueMeasure_2

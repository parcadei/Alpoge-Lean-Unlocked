module
public import P.ExistsBoundedLocalIdealExpansion_M19127
import P.TransferInvariantValuationPredicate_M75190
import P.CombineIterateBounds_M80034

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

structure CoreHypotheses (M : Fin_101.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  adj_100 : Mri_100.compatible_ring_filtrations z z'
  int : is_bounded_integral_filtration z R
namespace CoreHypotheses
variable (c : CoreHypotheses M)
private theorem chosen_chart_conditions : FiniteMatrixSums_1.ValuedChartConditions c.z c.z' c.R (FiniteMatrixSums_1.exists_valued_chart c.adj_100 c.int).choose :=
  (FiniteMatrixSums_1.exists_valued_chart c.adj_100 c.int).choose_spec
theorem is_integral_of_jet_coordinates : is_bounded_integral_filtration c.z' c.R := FiniteMatrixSums_1.bounded_integral_filtration_dual c.adj_100 c.int
theorem compatible_pair_smul_1 (n : ℕ) : Mri_100.compatible_ring_filtrations ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.adj_100.smul n
def smul (n : ℕ) : CoreHypotheses M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.compatible_pair_smul_1 n, c.int.smul n⟩
def submodule_value_eq_limit (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ deriv_eq_sum_of_weighted_sum fun _ => c.z.step m) ⊔ deriv_eq_sum_of_weighted_sum fun _ => c.z.step (m + 1)) ⊓ deriv_eq_sum_of_weighted_sum fun _ => c.z'.step (-m)
theorem monotone_submodule_value (ι : Type) [Fintype ι] : Monotone (c.submodule_value_eq_limit ι) := fun _ _ h => FiniteMatrixSums_1.mem_graded_fraction_generators_mono h
theorem limit_submodule_measure_eq (ι : Type) [Fintype ι] (S : M.Sub ι) : Fin_101.eta_100 (c.submodule_value_eq_limit ι S) = Fin_101.eta_100 S := c.chosen_chart_conditions.rank_transport_eq S
theorem submodule_limit_top (ι : Type) [Fintype ι] : c.submodule_value_eq_limit ι ⊤ = ⊤ := c.chosen_chart_conditions.top_valuation_decomposition
theorem submodule_limit_bot (ι : Type) [Fintype ι] : c.submodule_value_eq_limit ι ⊥ = ⊥ := c.chosen_chart_conditions.valuation_transfer_bot
theorem map_submodule_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.submodule_value_eq_limit ι A).map t ≤ c.submodule_value_eq_limit κ (A.map t) := c.chosen_chart_conditions.map_transfer_le t A
theorem submodule_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.submodule_value_eq_limit ι (B.exi_108 t) ≤ (c.submodule_value_eq_limit κ B).exi_108 t := c.chosen_chart_conditions.transfer_comap_le t B
theorem submodule_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.submodule_value_eq_limit (ι ⊕ κ) (A.sum_index_submodule B) = (c.submodule_value_eq_limit ι A).sum_index_submodule (c.submodule_value_eq_limit κ B) := c.chosen_chart_conditions.transfer_sum_index A B
def siegel_value_le_of_polynomial_map : Fin_101.MeasurePreservingSubmoduleMap M M where
  transfer_invariant_valuation_predicate ι _ := ⟨c.submodule_value_eq_limit ι, c.monotone_submodule_value ι⟩
  rank_transport_eq ι _ := c.limit_submodule_measure_eq ι
  top_valuation_decomposition ι _ := c.submodule_limit_top ι
  map_le := c.map_submodule_le
  le_comap := c.submodule_comap_le
  transfer_sum_index := c.submodule_sum
theorem filtration_pair_compatibility (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 c.z c.z' (c.submodule_value_eq_limit Unit S) := c.chosen_chart_conditions.transfer_filtered S
theorem compatible_submodule_fixed {S : M.Sub Unit} (h : Mri_100.filtration_pair_compatible_1 c.z c.z' S) : c.submodule_value_eq_limit Unit S = S := c.chosen_chart_conditions.transfer_eq_self h
theorem bilinear_form_preserved (x : M.F) : matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x) c.z = matrix_family_bilinear_form x c.z := by
  have key : ∀ S : M.Sub Unit, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (FiniteMatrixSums_1.transfer_invariant_valuation_predicate c.z c.z' S)) c.z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) c.z :=
      fun S => by
    have h₁ := c.int.bilinear_form_add_eq_sum (FiniteMatrixSums_1.transfer_invariant_valuation_predicate c.z c.z' S)
    rw [c.chosen_chart_conditions.rank_transport_eq, Finset.sum_congr rfl fun i _ => c.chosen_chart_conditions.eventual_subspace_bound S _] at h₁
    linarith [c.int.bilinear_form_add_eq_sum S]
  rw [Mri_100.integrable_and_pairing_eq_integral, Mri_100.integrable_and_pairing_eq_integral]
  simp only [show ∀ a, (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x).step a = FiniteMatrixSums_1.transfer_invariant_valuation_predicate c.z c.z' (x.step a) from fun _ => rfl,
    key]
end CoreHypotheses

theorem CoreHypotheses.exists_orthogonal_filtration_projections (c : CoreHypotheses M) : ∃ π : ℤ → M.toint_102.admissible_endomorphisms, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, int_102.Sub.transform_submodule (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, int_102.Sub.transform_submodule (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, int_102.Sub.transform_submodule (π i) ⊤) ∧
    ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 c.z c.z' S ↔ ∀ m, S.transform_submodule (π m) ≤ S :=
  ⟨FiniteMatrixSums_1.one_le_valuation_of_integral_ratios _, c.chosen_chart_conditions.step_projection_idempotent, fun _ _ h => c.chosen_chart_conditions.valuation_mul_eq_zero_of_ne h, c.chosen_chart_conditions.sum_over_fibers_1,
    c.chosen_chart_conditions.transform_top_eq_inf_steps, c.chosen_chart_conditions.step_eq_sup_ge, c.chosen_chart_conditions.opposite_step_eq_sup_le, c.chosen_chart_conditions.com_101⟩
theorem exists_compatible_filtrations {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CoreHypotheses M, c.R = R ∧ c.z = filtration_eq_self_of_bounded R ((δ⁻¹ • n).represents_ultralimit_scalar_action θ) ∧
      (∀ S, Mri_100.filtration_pair_compatible_1 n n' S → Mri_100.filtration_pair_compatible_1 c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have prime_measure_eq_3 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have hφ := FiniteMatrixSums_1.backward_orbit_of_relation_weight (θ := θ) (R := R) prime_measure_eq_3
  have hφ' := FiniteMatrixSums_1.backward_orbit_of_reflected_weight (θ := θ) (R := R) prime_measure_eq_3
  rw [← FiniteMatrixSums_1.filtration_comp_rescale prime_measure_eq_3 n]
  have int : is_bounded_integral_filtration (Mri_100.comp _ hφ n) R := FiniteMatrixSums_1.filtration_comp_rescale prime_measure_eq_3 n ▸ bounded_integral_filtration_of_element R _
  exact ⟨⟨_, _, R, h.comp _ hφ hφ', int⟩, rfl, rfl, fun S hS => h.filtration_pair_compatible_comp _ hφ hφ' hS,
    fun m lo hi => FiniteMatrixSums_1.composition_step_eq prime_measure_eq_3 n' lo hi⟩
theorem exists_cell_measure_of_steps {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CoreHypotheses M, c.R = R ∧ c.z = filtration_eq_self_of_bounded R ((δ⁻¹ • n).represents_ultralimit_scalar_action θ) ∧
      ∀ S, Mri_100.filtration_pair_compatible_1 n n' S → Mri_100.filtration_pair_compatible_1 c.z c.z' S :=
  (exists_compatible_filtrations h hδ θ R).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
end weighted_atlas_transform
namespace PrimeLocalAnalysis
export weighted_atlas_transform (CoreHypotheses)
end PrimeLocalAnalysis
end Ari_102

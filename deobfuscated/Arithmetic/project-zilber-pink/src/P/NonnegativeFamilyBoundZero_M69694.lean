module
public import P.ObservableRelationPrimePowerZeroOne_M54326

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeBilinearForms
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem nonnegative_family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem zero_family_tsub_eq_zero (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem local_mean_square_zero_2 (θ : ℝ≥0) : PrimeLocalAnalysis.mat_100 W θ (0 : W.M.F) = 0 := by
  have h := prime_power_filtration_sum_eq S (nonnegative_family_bound_zero_1 1) (nonnegative_family_bound_zero_1 1) θ (j := 0)
  rw [zero_family_tsub_eq_zero, sum_filtration_increments_zero_1 S (PrimeIndexedMeasures.prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable, sum_filtration_increments_zero_1 S (PrimeIndexedMeasures.prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable, box_zero_eq_top] at h
  exact h

theorem sum_filtration_increments_succ {j : ℕ} (ha : nonnegative_function_family_bound (j + 1) a) (hc : nonnegative_function_family_bound (j + 1) c) (θ : ℝ≥0)
    {E E' : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E E')) :
    PrimeLocalAnalysis.mat_100 W θ (sum_filtration_increments S (j + 1) a E ⊞₂ sum_filtration_increments S (j + 1) c E') =
      sum_filtration_increments S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ sum_filtration_increments S (j + 1) (fun i μ => c i μ - θ) E' := by
  have ad_mul_vec_mem : PrimeIndexedMeasures.GeneralPosition_1 (PrimeIndexedMeasures.prime_index_block p j 0 1) (PrimeIndexedMeasures.relation_term_family p j 0 1) := PrimeIndexedMeasures.general_position_of_ne_1 (by norm_num)
  have u0 : siegel_uniformization_1 (PrimeIndexedMeasures.prime_power_residue_family p j 0) := (PrimeIndexedMeasures.prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable
  have u1 : siegel_uniformization_1 (PrimeIndexedMeasures.prime_power_residue_family p j 1) := (PrimeIndexedMeasures.prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable
  have hu : bou_100 (PrimeIndexedMeasures.relation_term_family p j 0 1)
      (sum_filtration_increments S (j + 1) a (PrimeIndexedMeasures.prime_power_residue_family p j 0) ⊞₂ sum_filtration_increments S (j + 1) c (PrimeIndexedMeasures.prime_power_residue_family p j 1)) :=
    exists_uniform_witt_bound_1 (((equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line u0).mono observable_relation_prime_power_zero_one) (((equivariant_sum_filtration_increments S hc).eqv.exists_base_coordinates_of_galois_stable_line u1).mono coordinate_pair_relation)
  obtain ⟨g, hg, hg'⟩ := siegel_uniformization_1.weight_three_modular_form_comparison ad_mul_vec_mem.eventually_norm_sub_fderiv_le_second_variable hE
  subst hg hg'
  rw [← (equivariant_sum_filtration_increments S ha).eqv g _ u0, ← (equivariant_sum_filtration_increments S hc).eqv g _ u1, ← smul_box_add, ← smul_local_average g (hu.parameter_condition_of_local ad_mul_vec_mem.eventually_norm_sub_fderiv_le_second_variable.1) θ,
    prime_power_filtration_sum_eq S ha hc θ, smul_box_add, (equivariant_sum_filtration_increments S (nonnegative_family_bound_sub ha θ)).eqv g _ u0,
    (equivariant_sum_filtration_increments S (nonnegative_family_bound_sub hc θ)).eqv g _ u1]

theorem sum_filtration_increments_zero (a : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ 0)) : sum_filtration_increments S 0 a E = 0 := by
  simp [sum_filtration_increments, prime_power_fiber_scaling_finset_sum]

end com_125.Cone.PrimeBilinearForms

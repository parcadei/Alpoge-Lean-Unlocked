import P.PrimePowerEvaluation_M69035
import P.PrimeIndexCountEqCard_M04007

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : prime_measure_space_2 p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_shift_zero {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.NormalizedWeightCoordinates dep → M) :
    G.exists_fraction_of_adjoin_eq dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.exists_fraction_of_adjoin_eq]

omit [Fintype ι] [NeZero p] in
private theorem coordinate_matrix_eq_one : Matrix.of (exists_unit_coords_same_valuation dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, exists_unit_coords_same_valuation, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ} {E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)}
  (hξ : SumPullbackCompatibility ζ ξ κ) (hE : siegel_uniformization_1 fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem residue_weight_at_zero (s t : G.FilteredNilpotentGenerators dep → ℝ≥0) (c : ℝ) :
    weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ ⟨0, s, t, c⟩ = G.independent_residue_weight ζ E σ ⟨0, s, t, c⟩ := by
  simp only [weighted_residue_subobject, G.independent_residue_weight, weight_shift_zero, coordinate_matrix_eq_one, hξ.base E _ hE]

private theorem ultrascale_matrix_identity (hB : Nonempty (G.FilteredNilpotentGenerators dep)) (s : RationalUltrascale) :
    (G.RationalUltrascale.M dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (G.independent_residue_weight ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.PrimeResidueFields.le_ultrascale_filtration s _ hB S, G.PrimeResidueFields.le_ultrascale_filtration s _ hB S]
  simp only [G.RationalUltrascale.generator_lattice_pairs, G.RationalUltrascale.compact_chart_density_gluing, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, residue_weight_at_zero hξ hE]

private theorem polynomial_atlas_of_filtered_generators (hB : Nonempty (G.FilteredNilpotentGenerators dep)) (s : RationalUltrascale) :
    (G.RationalUltrascale.Pol_101 dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (G.independent_residue_weight ζ E σ) := by
  rw [G.RationalUltrascale.Pol_101, G.RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_inf, ultrascale_matrix_identity hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [BoundedLatticePairs.fold_eval_le_iff, List.forall_mem_map, BoundedLatticePairs.eval_atom_1, G.RationalUltrascale.mat_100, G.RationalUltrascale.compact_chart_density_gluing, residue_weight_at_zero hξ hE]
end Zero

theorem prime_measure_condition_holds_1 : residue_evaluation_eq_weighted_sup := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.FilteredNilpotentGenerators dep => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ T then (1 : ℝ≥0) else 0) = exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [exists_bounded_eliminant_of_invariant_family, exists_field_extension_of_integral, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, h]
  have scale : ((G.o097893 dep T : ℝ) * s.A - θ * s.N) * σ = ((exists_field_extension_of_integral dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.PrimeResidueFields.prime_index_count_eq_card, hA, hN]
    ring
  simp only [G.RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, ultrascale_matrix_identity hC.exists_nonsingular_derivative_matrix d.eventually_norm_sub_fderiv_le_second_variable σ hB s,
    polynomial_atlas_of_filtered_generators hC.exists_nonsingular_derivative_matrix d.eventually_norm_sub_fderiv_le_second_variable σ hB s, G.prime_residue_principles.eval_prime_model d hB hA, G.prime_residue_principles.eval_polynomial_atlas d hB hA hN hΔ]
  simp only [characteristic_weight_submodule, weighted_residue_subobject, G.RationalUltrascale.mab_100, weight, scale]

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6

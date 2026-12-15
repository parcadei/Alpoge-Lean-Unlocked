import P.PrimePowerEvaluation_M69035

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

namespace prime_power_evaluation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev projective_family_criterion (V : Type) [Zero V] : G.WeightedResidueData dep Unit → G.WeightedResidueData dep V := G.WeightedResidueData.map fun _ => (0 : V)

theorem map_combine_lattice_pairs {α β : Type} (f : α → β) (x : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (BoundedLatticePairs.combine_lattice_pairs x l).map f = BoundedLatticePairs.combine_lattice_pairs (x.map f) (l.map (BoundedLatticePairs.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (BoundedLatticePairs.inf (y.map f)) ih

theorem map_fold_lattice_pairs {α β : Type} (f : α → β) (x : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (BoundedLatticePairs.fold_lattice_pairs x l).map f = BoundedLatticePairs.fold_lattice_pairs (x.map f) (l.map (BoundedLatticePairs.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (BoundedLatticePairs.sup (y.map f)) ih

variable (dep) (s : RationalUltrascale) (V : Type) [Zero V]

theorem ultrascale_map_of_zero_preserving : (G.RationalUltrascale.M dep s (V := Unit)).map (projective_family_criterion V) = G.RationalUltrascale.M dep s (V := V) := by
  unfold G.RationalUltrascale.M
  split
  · rfl
  · rw [map_combine_lattice_pairs, List.map_map]
    rfl

theorem atlas_map_of_zero : (G.RationalUltrascale.Pol_101 dep s (V := Unit)).map (projective_family_criterion V) = G.RationalUltrascale.Pol_101 dep s (V := V) := by
  show BoundedLatticePairs.inf (BoundedLatticePairs.map _ _) (BoundedLatticePairs.map _ _) = _
  rw [ultrascale_map_of_zero_preserving, map_fold_lattice_pairs, List.map_map]
  rfl

theorem weighted_prime_sum_formula (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.RationalUltrascale.S dep s (V := Unit) (.c ω γ)).map (projective_family_criterion V) = G.RationalUltrascale.S dep s (V := V) (.c ω γ) := by
  show BoundedLatticePairs.sup (BoundedLatticePairs.inf (BoundedLatticePairs.map _ _) _) (BoundedLatticePairs.map _ _) = _
  rw [ultrascale_map_of_zero_preserving, atlas_map_of_zero]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem translate_zero_1 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.NormalizedWeightCoordinates dep → M) :
    G.exists_fraction_of_adjoin_eq dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.exists_fraction_of_adjoin_eq]

omit [Fintype ι] [NeZero p] in
theorem coordinate_matrix_eq_one : Matrix.of (exists_unit_coords_same_valuation dep p) = 1 := by
  ext α γ
  simp [exists_unit_coords_same_valuation, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem residue_weight_composition (hc : ExactFibreBounds ζ ξ κ l) (hE : siegel_uniformization_1 fun ω α => E α ω) (σ : ℝ) :
    weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ ∘ projective_family_criterion (ι → witt_vector_ring p) = G.independent_residue_weight ζ E σ ∘ projective_family_criterion (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, weighted_residue_subobject, G.independent_residue_weight, G.WeightedResidueData.map]
  rw [translate_zero_1, translate_zero_1, coordinate_matrix_eq_one, hc.exists_nonsingular_derivative_matrix.base E _ hE]

end prime_power_evaluation
open prime_power_evaluation in
theorem prime_power_evaluation_holds : prime_power_evaluation := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := residue_weight_composition hc hE σ
  have hM : (G.RationalUltrascale.M dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (G.independent_residue_weight ζ E σ) := by
    rw [← ultrascale_map_of_zero_preserving dep s (ι → witt_vector_ring p), ← ultrascale_map_of_zero_preserving dep s (ι → ZMod (p ^ n)), BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map, key]
  have hO : (G.RationalUltrascale.Pol_101 dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (G.independent_residue_weight ζ E σ) := by
    rw [← atlas_map_of_zero dep s (ι → witt_vector_ring p), ← atlas_map_of_zero dep s (ι → ZMod (p ^ n)), BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [ultrascale_value, G.weighted_residue_sum, hM, hO]
  · rw [← weighted_prime_sum_formula dep s (ι → witt_vector_ring p), ← weighted_prime_sum_formula dep s (ι → ZMod (p ^ n)), BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map, key]

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6

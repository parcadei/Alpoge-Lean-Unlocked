import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem generator_evaluation_fraction (z : ι → ℤ) (F : NormalizedWeightCoordinates dep → augmented_index_sum) :
    G.exists_fraction_of_adjoin_eq dep z F = cont_diff_at_complex_linear_apply (incidence_update (fun β : FilteredNilpotentGenerators dep => (β, false)) (fun β => (β, true)) fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.exists_fraction_of_adjoin_eq, cont_diff_at_complex_linear_apply, incidence_update]
  · simp [G.exists_fraction_of_adjoin_eq, cont_diff_at_complex_linear_apply, incidence_update]

theorem normalized_coordinate_split : FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem weight_norm_mono {n : ℕ} (s t : FilteredNilpotentGenerators dep → ℝ≥0) (ξ : ℝ≥0) (β : FilteredNilpotentGenerators dep) (hst : s β ≤ t β) (l : ℕ) :
    norm_kronecker_eq_mul (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ norm_kronecker_eq_mul (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold norm_kronecker_eq_mul
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem core_condition_holds_2 : disjoint_index_blocks_core_condition := by
  intro _ h_arg_3926 A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [generator_evaluation_fraction]
  refine h_arg_3926 K (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) (fun β => (β, true)) (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) F _ y e i m
    normalized_coordinate_split fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (weight_norm_mono s t ξ β h)
  · exact Or.inl h

end w_arith.E.RationalUltrascale

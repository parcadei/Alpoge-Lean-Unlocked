import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E.RationalUltrascale (FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem normalized_coordinate_split {ι : Type} {dep : ι → ℕ} :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem weight_norm_mono {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : FilteredNilpotentGenerators dep → ℝ≥0)
    (ξ : ℝ≥0) (β : FilteredNilpotentGenerators dep) (hst : s β ≤ t β) (l : ℕ) :
    norm_kronecker_eq_mul (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      norm_kronecker_eq_mul (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold norm_kronecker_eq_mul
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem core_condition_holds_2 : disjoint_index_blocks_core_condition := by
  intro h_le_4187 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : normalized_weight_polynomial K dep z' = weighted_incidence_operator (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) - K.val (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)))
      (normalized_weight_polynomial K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq, weighted_incidence_operator]
      simp
      ring
    · simp [normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq, weighted_incidence_operator]
  rw [hfr]
  refine ((h_le_4187 K hK F (normalized_weight_polynomial K dep z)).finite_polynomial_system_estimate (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep))
    (fun β => (β, true)) _ _ y e i m normalized_coordinate_split fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (weight_norm_mono s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

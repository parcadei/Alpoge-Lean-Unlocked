import P.InvariantSiegelFamily_M72022
import P.Data_M68939
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_3.finite_place_chordal_distance_properties
open AlgebraicCoordinates_1 MvPolynomial Module IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal
noncomputable section

def ultrascale_coordinate_algebra (σ : RationalUltrascale) : ValuedPolynomial_5.ContainsSpecialLinear_1.Equ_100 where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.padic_limit_eq_of_congruent _).trans (σ.normalized_limit_const ofReal_ne_top)
theorem projector_algebra_iff_finite_weight (σ : RationalUltrascale) (a : σ.Q) : (ultrascale_coordinate_algebra σ).GeneratedFunctionAlgebra a ↔ ArithmeticProjectorData a ∧ σ.recursive_weight_bound ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem witt_lift_exp_compatibility (σ : RationalUltrascale) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ ArithmeticProjectorData a ∧ σ.recursive_weight_bound ![1, a] ≠ ⊤ :=
  (ultrascale_coordinate_algebra σ).exists_subfield_generated_functions.imp fun _ h a => (h a).trans (projector_algebra_iff_finite_weight σ a)
theorem weight_ne_top_of_coordinate_bounds (σ : RationalUltrascale) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, ArithmeticProjectorData (a i) ∧ σ.recursive_weight_bound ![1, a i] ≠ ⊤) : σ.recursive_weight_bound a ≠ ⊤ :=
  (ultrascale_coordinate_algebra σ).weight_ne_top_of_coordinate_bounds a fun i => (projector_algebra_iff_finite_weight σ _).2 (h i)

end
end ValuedFieldExtensions_3.finite_place_chordal_distance_properties

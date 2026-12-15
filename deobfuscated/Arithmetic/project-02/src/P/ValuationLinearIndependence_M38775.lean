import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem h_arg_8775.fin (cl : Bou_101) {L : Type} [Field L] (S : FiniteFieldFamily L) (n : ℤ) (E : ∀ i, CartierDivisor L (S.K i)) :
    Module.Finite L (S.FilteredRationalSection n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.component_divisor i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.field_algebra_condition_18 _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.component_divisor i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem valuation_linear_independence_1 : valued_basis_comparison := by
  intro cl sk admissible_polynomial_family_estimate L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.component_divisor i + E i)).finrank_adjoin_le_card_of_galois_labels = n * S.d i + (E i).finrank_adjoin_le_card_of_galois_labels := fun i => by
    rw [← add_assoc, ← smul_add, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, FiniteFieldFamily.d]
  refine ⟨h_arg_8775.fin cl S n E, (admissible_polynomial_family_estimate L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

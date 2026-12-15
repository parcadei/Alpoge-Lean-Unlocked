import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem polynomial_valuation_condition_16 : polynomial_valuation_condition_27 := by
  intro c k F _ _ _ hc X
  have : CharZero k := hc.field_identity_eq
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨G, _, _, _, _, _, _, hG, hE⟩ := c.extension_condition_5 k F (AlgebraicClosure F)
  obtain ⟨hD, hA⟩ := c.derivation_extension k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨hP, hU⟩ := c.intermediate_polynomial_condition_22 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨D', hD'⟩ := hD X.D
  have key : ∀ (P : Place_1 k F) (P' : Place_1 (AlgebraicClosure F) G),
      (∀ f, P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F G f) = P.valuation_pow_degree_le_of_total_degree_le f) ↔ P'.R.comap (algebraMap F G) = P.R := by
    intro P P'
    constructor
    · intro h
      ext f
      rw [ValuationSubring.mem_comap, c.field_algebra_condition_4 _ _ P', c.field_algebra_condition_4 _ _ P]
      unfold Place_1.finrank_le_sum_local_contributions
      rw [h f, map_eq_zero]
    · intro h
      rcases hP P' with ⟨P₀, h₀, h₁⟩ | h₀
      · obtain rfl : P₀ = P := place_ext_of_ring_eq (h₀.symm.trans h)
        exact h₁
      · refine absurd ?_ P.ne_top
        rw [← h, eq_top_iff]
        intro f _
        rw [ValuationSubring.mem_comap, c.field_algebra_condition_4 _ _ P']
        exact h₀ f
  refine ⟨{ Φ := AlgebraicClosure F, G := G, i := IsScalarTower.toAlgHom k F _, j := IsScalarTower.toAlgHom k F G
            Y := ⟨algebraMap F G X.x, D', by rw [hD', X.hD, map_one]⟩
            is_algebraic_of_is_integral_adjoin := fun e => ?_
            integral_basis_comparison := c.genus_base_change k F (AlgebraicClosure F) G hc hG hE
            inj := hE.2
            frame := ⟨rfl, hD'⟩
            exists_finsupp_finite_place_exponents := fun P' => (hP P').imp (fun ⟨P, _, h⟩ => ⟨P, h⟩) id
            above := fun P => ?_
            aev_100 := fun d a h => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) e
    exact ⟨p, hp, he⟩
  · obtain ⟨P', h, hu⟩ := hU P
    exact ⟨P', (key P P').2 h, fun P'' h'' => hu P'' ((key P P'').1 h'')⟩
  · obtain ⟨a', ha', -⟩ := c.algebraic_field_condition_2 F (AlgebraicClosure F) a
    obtain ⟨A, h₁, h₂⟩ := hA a a' d h fun e => by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F), ha', h e, ← IsScalarTower.algebraMap_apply]
    exact ⟨a', A, h₂, ha', h₁⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

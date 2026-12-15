import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

theorem absolute_value_valuation_compatibility_14 : vanishing_bound_abs_value_estimate := by
  intro hRS h_mem_1883 hH h_loc_13804 hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, derivation_residue_set X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have height_comparison_of_auxiliary_hypotheses : 0 ≤ first_factor_relation_of_product (hom_100 β) X b 2 η :=
    (hH k K X s b hb (hom_100 β) (fun a => (β a).2) (by simp [hom_100]) (fun a a' => by simp [hom_100]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), derivation_residue_set X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases eva_108 : π.1 = π.2
      · simpa [eva_108] using height_comparison_of_auxiliary_hypotheses
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => eva_108 (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (h_loc_13804 k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : integral_and_residue_independent (hom_100 β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ first_factor_relation_of_product (hom_100 β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => integral_and_residue_independent (hom_100 β) X b 2 η (b π.1) (hom_100 β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using height_comparison_of_auxiliary_hypotheses
  · intro u
    rw [(h_mem_1883 k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [arithmetic_function_family_of_intertwining]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end w_arith.ValuedFieldExtensions_5.Val

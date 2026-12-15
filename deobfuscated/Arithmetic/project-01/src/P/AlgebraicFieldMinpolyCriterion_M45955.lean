module
public import P.AlgebraicMemRangeOfProperFlatModel_M08599

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.dedekind_domain_ideal_condition

public theorem algebraic_field_minpoly_criterion : algebraic_mem_range_of_proper_flat_model := by
  intro L K F _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently x hx
  classical
  have coefficient_linear_map_3 : ∀ (N : ℕ) (e : Fin N → K), LinearIndependent L e → LinearIndependent base_field (ψ ∘ e) := by
    have h := nonvanishing_on_closed_ball_of_frequently.2.1
    have h₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have h₂ : (algebraMap base_field F).toAlgebra = ‹Algebra base_field F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [h₁, h₂] at h
    exact h
  have hint : IsIntegral base_field (ψ x) := IsIntegral.map_of_comp_eq a ψ nonvanishing_on_closed_ball_of_frequently.1.symm hx.isIntegral
  obtain ⟨z, hz⟩ : ψ x ∈ Set.range (algebraMap base_field F) :=
    minpoly.mem_range_of_degree_eq_one base_field (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible base_field (minpoly.irreducible hint))
  by_contra hxL
  have hind : LinearIndependent L ![(1 : K), x] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
      exact ⟨(map_eq_zero_iff _ (algebraMap L K).injective).1 hst, rfl⟩
    · exfalso
      have ht' : algebraMap L K t ≠ 0 := (map_ne_zero _).2 ht
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have hx' : x = -algebraMap L K s / algebraMap L K t := by
        rw [eq_div_iff ht']
        linear_combination hst
      exact hxL ⟨-(s / t), by rw [hx', map_neg, map_div₀, neg_div]⟩
  have h2 := Fintype.linearIndependent_iff.1 (coefficient_linear_map_3 2 ![1, x] hind) ![z, -1] (by
    simp [Fin.sum_univ_two, hz, Algebra.smul_def])
  exact absurd (h2 1) (by simp)

end w_arith.AbelianHeights_1.Dual.dedekind_domain_ideal_condition

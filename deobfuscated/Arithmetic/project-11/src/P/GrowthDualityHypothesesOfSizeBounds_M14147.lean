import P.EvalMonomialMem_M82140
import P.MultiIndexWeightLePow_M70499
import P.MapWittPolynomialEval_M18326
import P.MulMemMulWeightFiltration_M21240
import P.CartierImageCondition_M63012
import P.EvalMonomialMemWeightFiltration_M71654

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem exists_uniform_growth_exponent (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : IntegralPolynomialModel.finite_pair_condition p K n den num := by
  intro c t hn ht hden hnum h_loc_16210
  exact ⟨polynomial_index_endomorphism p K n den num t, fun N A => torus_substitution_mul den num t N A,
    torus_substitution_one den num hn ht,
    fun τ t₀ γ A h0 hτ hA => torus_substitution_weight_bound den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => sum_variable_degree_estimate den num hn ht hden hnum h_loc_16210 hb hA hV⟩

theorem growth_duality_hypotheses_of_size_bounds : IntegralPolynomialModel.polynomial_tower_condition := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => exists_uniform_growth_exponent p K n α β den num, integral_witt_polynomial_model p K n, cartier_image_property p K n,
    cartier_image_condition_1 p K n, clear p K n⟩

end ExplicitBounds_1.PolynomialDegreeBounds_1

module
public import P.DerivationMinorTerm_M40232
public import P.CoefficientValuation_M70106
public import P.MultivariatePolynomialCriterion_M25135
public import P.PolynomialArithmeticCondition_M17874
public import P.EvalClearDenominators_M09663
public import P.ExistsCommutingLatticeUnit_M73979

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
namespace valuation_growth_bound
open MvPolynomial w_arith.V.EffectiveForm_1

theorem rename_some_weighted_homogeneous {ι k : Type} [Field k] (c : MvPolynomial ι k) :
    (rename (some : ι → Option ι) c).IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using isWeightedHomogeneous_C (fun o : Option ι => o.elim 1 fun _ => 0) a
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf =>
    simpa using hf.mul (isWeightedHomogeneous_X k (fun o : Option ι => o.elim 1 fun _ => 0) (some i))

theorem directional_valuation_bound_of_top (hA : coefficient_valuation_condition_2) (blo_104 : exists_frobenius_derivation_on_etale_pair) (hR : prime_factor_not_dvd_rename_succ)
    (hB : derivation_minor_etale_valuation_condition) (hH : derivation_minor_etale_valuation_hypothesis) : valuation_growth_bound := by
  intro hIJ h_loc_4065 ι α β γ K _ _ _ _ s s' ρ b n w θ u v π ha hS p _ hp d m z i hz
  obtain ⟨c, hc0, hc⟩ := hS p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) d z hz
  refine ⟨c, hc0, fun j a => ?_⟩
  set G : MvPolynomial (Option ι) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    (rename some c * (X (some (v j)) * X (some (θ a))) ^ p * X (some (u i)) ^ b * X none ^ (p + b)) ^ m with hG
  have h_loc_2234 : G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) ((p + b) * m) := by
    have hX : ∀ l : ι, (X (some l) : MvPolynomial (Option ι) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 0 := fun l => by
      simpa using isWeightedHomogeneous_X (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun o : Option ι => o.elim 1 fun _ => 0) (some l)
    have hT : (X none : MvPolynomial (Option ι) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 1 := by
      simpa using isWeightedHomogeneous_X (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun o : Option ι => o.elim 1 fun _ => 0) none
    have h := (((((rename_some_weighted_homogeneous c).mul (((hX (v j)).mul (hX (θ a))).pow p)).mul
      ((hX (u i)).pow b)).mul (hT.pow (p + b))).pow m)
    convert h using 1
    simp [smul_eq_mul, mul_comm]
  obtain ⟨P, hP⟩ := hB h_loc_4065 ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G fun S _ _ O t y f hf => by
    have := hA hIJ blo_104 hR ι α β γ K s' ρ b n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) ha c hc S O t y f hf i j a
    simpa [G, aeval_rename, Function.comp_def] using pow_mem this m
  obtain ⟨P', h_arg_3745, hP'⟩ := hH ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G _ P h_loc_2234 hP
  refine ⟨P', h_arg_3745, fun S _ _ t y D hD hF => ?_⟩
  dsimp only
  rw [hP' S t y D hD hF]
  simp [G, aeval_rename, Function.comp_def]

end valuation_growth_bound

public theorem valuation_growth_le : valuation_growth_bound :=
  valuation_growth_bound.directional_valuation_bound_of_top valuation_growth_bound.coefficient_valuation valuation_growth_bound.multivariate_polynomial_criterion_48
    valuation_growth_bound.polynomial_arithmetic_condition valuation_growth_bound.valuation_polynomial_condition_23
    valuation_growth_bound.polynomial_coefficient_criterion

end w_arith.AbelianHeights_1.GradedOperatorExpansion

import P.Core_M92971
import P.InvariantSiegelFamily_M19391
set_option autoImplicit false

namespace ArithmeticPolynomials_5.B.PolynomialElimination_1
open MvPolynomial AlgebraicCoordinates_1 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
theorem scalar_tower_polynomial_comparison : finite_valuation_condition_4 := fun σ _ e => by
  classical
  refine (Set.encard_le_encard_of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := SetLike.coe (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ))) (fun H h => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun μ => ?_))
      fun H h H' h' q => ?_).trans ?_
  · beta_reduce
    generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2
      · simp [notMem_support_iff.1 hs]
    rw [Finset.mem_Icc]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · simpa using congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.1, z H' h'.1]
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Int.card_Icc, show (((2 ^ e : ℕ) : ℤ) + 1 - -(2 ^ e : ℕ)).toNat = 2 ^ e + 2 ^ e + 1 by generalize 2 ^ e = x; omega, Nat.cast_le]
  have a : e ≤ T 0 (e + card σ) := exists_alg_hom_of_relations 0
  have b : card σ ≤ T 0 (e + card σ) := exists_alg_hom_of_relations 0
  exact flat_local_transfer_1 6 0 (Le.pow (Le.add (Le.add (Le.pow (.bounded_projection_nat_cast (by decide)) (.measure_singleton_eq_zero a)) (Le.pow (.bounded_projection_nat_cast (by decide)) (.measure_singleton_eq_zero a))) (.bounded_projection_nat_cast (by decide)))
    (Le.pow (Le.add (.measure_singleton_eq_zero a) (.bounded_projection_nat_cast (by decide))) (.measure_singleton_eq_zero b)))

end ArithmeticPolynomials_5.B.PolynomialElimination_1

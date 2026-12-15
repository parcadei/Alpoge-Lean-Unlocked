module
public import Q.AdditionFormulaDerivatives_M63779
public import Q.MemFiltrationIffSupported_M28486
public import Q.NormKroneckerEqMul_M85062
public import Q.PolynomialBoundOfScaling_M77866
public import Q.AevalPderivPolynomialAeval_M63624

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialCoefficients_10

theorem exists_bounded_degree_rename {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : weighted_polynomial_relation_1 (vector_weight_1 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hp0 : 0 < p := by omega
  obtain ⟨H₀, h_loc_107⟩ := exists_rename_eq_of_vars_subset_range H _ (Prod.mk_left_injective 0)
    fun v wed_100 => by
      obtain ⟨d, hd, h_loc_15804⟩ := (mem_vars_iff_mem_support v).1 wed_100
      have h1 := Finsupp.le_weight_of_ne_zero' (vector_weight_1 p) (Finsupp.mem_support_iff.1 h_loc_15804)
      refine ⟨v.1, Prod.ext rfl (by_contra fun h => ?_)⟩
      have := Nat.le_self_pow (Ne.symm h) p
      have := hH d hd
      simp only [vector_weight_1] at h1
      omega
  refine ⟨H₀, h_loc_107, le_trans (b := H.totalDegree) ?_
    (Finset.sup_le fun a ha => (Finset.sum_le_sum fun v _ => ?_).trans (hH a ha))⟩
  · simpa [← h_loc_107, rename_rename, Function.comp_def, ← Function.id_def] using
      totalDegree_rename_le Prod.fst H
  · simpa [vector_weight_1] using Nat.le_mul_of_pos_right (a v) (pow_pos hp0 v.2)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end PolynomialCoefficients_10
open PolynomialCoefficients_10

end MultivariatePolynomial_2

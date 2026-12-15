module

public import P.DirectionalDerivativeNonnegCriterion_M94209
import P.ExistsExponentGeOfDegree_M81150

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

namespace homogeneous_span_condition_1

theorem variable_mem_radical_of_unique_zero {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have exc_101 : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [exc_101]

theorem subalgebra_fiber_estimate {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem homogeneous_one_fin_zero_eq_zero {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end homogeneous_span_condition_1

theorem coordinate_relation_ideal : homogeneous_span_condition_1 := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := homogeneous_span_condition_1.subalgebra_fiber_estimate _ (homogeneous_span_condition_1.variable_mem_radical_of_unique_zero ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [homogeneous_span_condition_1.homogeneous_one_fin_zero_eq_zero g hg]; exact zero_mem _⟩
  · exact ⟨q * k, AmpleCotangent_1.PolynomialHeights.polynomial_radical_condition K q k _ hq hk⟩

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

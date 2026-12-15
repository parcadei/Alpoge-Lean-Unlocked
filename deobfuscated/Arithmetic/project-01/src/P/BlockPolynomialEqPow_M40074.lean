import P.MvPolynomialCoordinateCondition_M29530

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace product_of_powers_dvd

theorem monomial_dvd_iff_le_support {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def block_relation_term (r m : ℕ) (y : SevenIndexConstraint r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem block_polynomial_eq_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) :
    idempotent_block_polynomial p K r m y = X (block_relation_term r m y) ^ p ^ m := by
  simp only [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X, exists_universal_support_polynomial, WittVector.coeff_mk, block_relation_term, block_index, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end product_of_powers_dvd

open product_of_powers_dvd in
theorem product_of_powers_divides : product_of_powers_dvd := by
  intro p _ K _ r m n y N Q hy hQ
  have wed_100 : Function.Injective fun j => block_relation_term r m (y j) := fun i j h =>
    hy (congrArg (fun v : RelationTerm (block_index r m) => v.1.1) h)
  have ten_101 : ∀ j, idempotent_block_polynomial p K r m (y j) ^ N j = monomial (Finsupp.single (block_relation_term r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [block_polynomial_eq_pow, ← pow_mul, X_pow_eq_monomial]
  have height_bound_prod : (∏ j, idempotent_block_polynomial p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (block_relation_term r m (y j)) (p ^ m * N j)) 1 := by
    simp only [ten_101, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, height_bound_prod, monomial_dvd_iff_le_support]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, block_relation_term r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (wed_100 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, ten_101, monomial_dvd_iff_le_support] at hj
    simpa using hj a ha (block_relation_term r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

import P.WeightedNormMulLe_M91932

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open Finset V V.ValuationIntegralityCriterion

namespace minor_exchange_inequality

theorem det_mul_coordinate_eq_sum (S : System) {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.CubicSplittingHeightData x v) (I : S.σ → S.σ ⊕ S.ν) (s : S.σ) {b : S.σ ⊕ S.ν} (hb : S.β b = S.β (.inl s)) :
    PolynomialAbsoluteValues.row_100 S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      PolynomialAbsoluteValues.row_100 S v (Function.update I t b) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = PolynomialAbsoluteValues.row_100 S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, PolynomialAbsoluteValues.row_100]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp
    · simp [hA, ht]
  have e := congrArg (fun y : S.σ → F =>
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
    (Matrix.mulVec_cramer A (fun r => v r b))
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
  have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
      x (.inl r) * ∑ t, A r t * PolynomialAbsoluteValues.row_100 S v (Function.update I t b) =
      ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
        PolynomialAbsoluteValues.row_100 S v (Function.update I t b) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← PolynomialAbsoluteValues.filtered_block_sum_eq_indicator S h]
    rfl
  have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
      PolynomialAbsoluteValues.row_100 S v I * x b := by
    simp only [mul_left_comm _ A.det, ← Finset.mul_sum, PolynomialAbsoluteValues.filtered_block_sum_eq_indicator S h, hb, ite_true]
    rfl
  rw [← lhs, ← rhs]
  exact e.symm

end minor_exchange_inequality

theorem minor_exchange_bound : minor_exchange_inequality := by
  classical
  intro S F _ x v h abv κ hκ I hI s b hb
  obtain ⟨t0, exc_101, h_arg_13487⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (x (I t)) * abv (PolynomialAbsoluteValues.row_100 S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp exc_101).2, ?_⟩
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      PolynomialAbsoluteValues.row_100 S v (Function.update I t b))
    (abv (x (I t0)) * abv (PolynomialAbsoluteValues.row_100 S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with h_loc_24784
      · rw [map_mul]
        exact h_arg_13487 t (by simp [← hI t, h_loc_24784])
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← minor_exchange_inequality.det_mul_coordinate_eq_sum S h I s hb, map_mul] at hsum
  rw [mul_comm (abv (x b)), mul_assoc]
  exact hsum

end w_arith.witt_homogeneous_certificate.derivation_place_condition

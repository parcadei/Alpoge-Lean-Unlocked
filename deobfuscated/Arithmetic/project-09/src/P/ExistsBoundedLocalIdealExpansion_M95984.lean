import P.WeightedFramePolynomials_M56032

open w_arith.Hyperbolic_1 w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.AlgebraicCoordinateIndependence

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def valuation_compatible_subalgebra (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  Dominates_1 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem valuation_compatible_iff_finite_tests : valuation_compatible_subalgebra k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, mul_vec_mem_kernel⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 mul_vec_mem_kernel⟩

theorem one_le_valuation_max_coordinate {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem valuation_compatible_subalgebra.exists_bounded_local_ideal_expansion : valuation_compatible_subalgebra k ξ J 0 :=
  valuation_compatible_iff_finite_tests.2 fun O _ _ _ => by simp

theorem valuation_compatible_subalgebra.add (h : valuation_compatible_subalgebra k ξ J w) (h' : valuation_compatible_subalgebra k ξ J w') :
    valuation_compatible_subalgebra k ξ J (w + w') := by
  refine valuation_compatible_iff_finite_tests.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (valuation_compatible_iff_finite_tests.1 h O hO i0 hmax) (valuation_compatible_iff_finite_tests.1 h' O hO i0 hmax))

theorem valuation_compatible_subalgebra.smul (c : k) (h : valuation_compatible_subalgebra k ξ J w) :
    valuation_compatible_subalgebra k ξ J (algebraMap k K c * w) := by
  refine valuation_compatible_iff_finite_tests.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (valuation_compatible_iff_finite_tests.1 h O hO i0 hmax)

theorem valuation_compatible_subalgebra.mul (h : valuation_compatible_subalgebra k ξ J w) (h' : valuation_compatible_subalgebra k ξ J' w') :
    valuation_compatible_subalgebra k ξ (J + J') (w * w') := by
  refine valuation_compatible_iff_finite_tests.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (valuation_compatible_iff_finite_tests.1 h O hO i0 hmax) (valuation_compatible_iff_finite_tests.1 h' O hO i0 hmax)

theorem valuation_compatible_subalgebra.mono (blo_104 : J ≤ J') (h : valuation_compatible_subalgebra k ξ J w) : valuation_compatible_subalgebra k ξ J' w := by
  refine valuation_compatible_iff_finite_tests.2 fun O hO i0 hmax => ?_
  exact (valuation_compatible_iff_finite_tests.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (one_le_valuation_max_coordinate hmax) blo_104)

theorem valuation_compatible_subalgebra.pol_100 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, valuation_compatible_subalgebra k ξ J (f a)) :
    valuation_compatible_subalgebra k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (valuation_compatible_subalgebra.exists_bounded_local_ideal_expansion : valuation_compatible_subalgebra k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem Wei_100.weighted_frame_linear_combination_2 {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, Wei_100 k x ξ E J (s a)) :
    Wei_100 k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine valuation_compatible_subalgebra.pol_100 _ _ fun a _ => ?_
  rw [mul_assoc]
  exact valuation_compatible_subalgebra.smul (c a) (h a b : valuation_compatible_subalgebra k ξ J _)

theorem Wei_100.prime_quotient_substitution_relations {E : ℕ} (Y : ProjectiveImageCriterion k K) {s : K} (h : Wei_100 k Y.x ξ E J s) :
    valuation_compatible_subalgebra k ξ J s := by
  simpa [valuation_compatible_subalgebra, Y.x_zero] using h 0

end w_arith.Hyperbolic_1.AlgebraicCoordinateIndependence

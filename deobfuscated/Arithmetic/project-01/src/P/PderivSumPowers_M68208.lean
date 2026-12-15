import P.ProjectiveKobayashiChain_M78943

namespace SmoothHypersurfaces_1.two_stage_encoding_bound
open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

theorem pderiv_sum_powers (e : ℕ) (j : Fin n) :
    pderiv j (∑ i, X i ^ (e + 1) : MvPolynomial (Fin n) A) = ((e + 1 : ℕ) : MvPolynomial (Fin n) A) * X j ^ e := by
  rw [map_sum, Finset.sum_eq_single j (fun i _ h => by simp [pderiv_X_of_ne h]) (by simp)]
  simp

theorem is_homogeneous_sum_pow (d : ℕ) : (∑ i, X i ^ d : MvPolynomial (Fin n) A).IsHomogeneous d :=
  .sum _ _ _ fun i _ => isHomogeneous_X_pow i d

theorem smooth_fermat_of_is_unit (e : ℕ) (h : IsUnit ((e + 1 : ℕ) : A)) :
    IsSmoothForm_1 (∑ i, X i ^ (e + 1) : MvPolynomial (Fin n) A) := by
  intro k _ φ x _ h2
  funext j
  have := h2 j
  rw [pderiv_sum_powers, ← coe_eval₂Hom, map_mul, map_natCast, map_pow, eval₂Hom_X'] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (map_natCast φ (e + 1) ▸ (h.map φ).ne_zero))

theorem fermat_partial_derivative_ideal (e : ℕ) (i : Fin n) : ∃ N : ℕ, (((e + 1 : ℕ) : ℤ) : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert (∑ i, X i ^ (e + 1)) (Set.range fun j => pderiv j (∑ i, X i ^ (e + 1) : MvPolynomial (Fin n) ℤ))) :=
  ⟨e, Ideal.subset_span (.inr ⟨i, by rw [Int.cast_natCast]; exact pderiv_sum_powers e i⟩)⟩

theorem not_smooth_binary_monomial : ¬ IsSmoothForm_1 (X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) := fun h => by
  have := h ℚ (RingHom.id ℚ) ![0, 1] (by simp) fun i => by simp [-coe_eval₂Hom]
  simpa using congrFun this 1

theorem not_smooth_integral_fermat_cubic : ¬ IsSmoothForm_1 (∑ i, X i ^ (2 + 1) : MvPolynomial (Fin 2) ℤ) := fun h => by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := h (ZMod 3) (Int.castRingHom _) ![1, -1] (by simp [-coe_eval₂Hom]) fun i => by
    rw [pderiv_sum_powers, ← coe_eval₂Hom, map_mul, map_natCast]
    exact mul_eq_zero_of_left rfl _
  simpa using congrFun this 0

end SmoothHypersurfaces_1.two_stage_encoding_bound

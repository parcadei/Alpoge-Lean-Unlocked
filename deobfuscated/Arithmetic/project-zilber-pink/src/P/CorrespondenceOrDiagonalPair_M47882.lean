import Mathlib
import P.ThetaDivisionTowerConstant_M61274
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C

namespace WeierstrassPolynomials

theorem correspondence_or_diagonal_pair (blo_104 : EllipticFunctionArithmetic.J.cm_invariance_under_polynomial_relation) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : valuation_sequence_condition_2 x i k) :
    diagonal_off_diagonal_coordinate_condition x i k ∨ (i ≠ k ∧ diagonal_off_diagonal_coordinate_condition x i i ∧ diagonal_off_diagonal_coordinate_condition x k k) := by
  unfold valuation_sequence_condition_2 at h
  by_cases hik : i = k
  · left
    unfold diagonal_off_diagonal_coordinate_condition
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : IsCM_1 (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold diagonal_off_diagonal_coordinate_condition
        rw [if_pos rfl]
        exact hc
      · unfold diagonal_off_diagonal_coordinate_condition
        rw [if_pos rfl]
        exact (blo_104 N _ _ hN).1 hc
    · left
      unfold diagonal_off_diagonal_coordinate_condition
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def dou_100 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_zero_locus_of_ideal p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ diagonal_off_diagonal_coordinate_condition x t.1 t.2.1 ∧
    diagonal_off_diagonal_coordinate_condition x t.2.2.1 t.2.2.2}

theorem polynomial_restriction_condition_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : complex_ideal_condition p) (T : Finset (Fin n)) :
    coordinate_ideal_condition_1 T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem diagonal_pair_ne_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end WeierstrassPolynomials

open WeierstrassPolynomials in
theorem field_condition_of_symplectic_form (hC : bounded_hypersurface_condition_2) (blo_104 : EllipticFunctionArithmetic.J.cm_invariance_under_polynomial_relation) : elliptic_small_parameter_valuation := by
  intro A B hA hU K _ _ _ n p hp hdim h_le_7064
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (dou_100 p t).Finite := by
    intro t
    by_cases eva_108 : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 eva_108
        (polynomial_restriction_condition_2 h_le_7064 _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (eva_108 hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', eva_108, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases correspondence_or_diagonal_pair blo_104 h1 with g1 | ⟨hik, ga, gb⟩
  · rcases correspondence_or_diagonal_pair blo_104 h2 with g2 | ⟨hik', coordinate_mem_of_residue_derivation, gb'⟩
    · exact ⟨(i, k, i', k'), hx, eva_108, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, diagonal_pair_ne_of_ne hik', coordinate_mem_of_residue_derivation, gb'⟩
  · exact ⟨(i, i, k, k), hx, diagonal_pair_ne_of_ne hik, ga, gb⟩

theorem intermediate_field_polynomial_condition_81 : intermediate_polynomial_condition_21 := fun hC blo_104 => field_condition_of_symplectic_form hC blo_104

theorem intermediate_field_of_bounded_hypersurface (hC : bounded_hypersurface_condition_2) : elliptic_small_parameter_valuation := field_condition_of_symplectic_form hC EllipticFunctionArithmetic.J.polynomial_matrix_result

end EllipticFunctionArithmetic.C

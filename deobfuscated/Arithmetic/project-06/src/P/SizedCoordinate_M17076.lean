module
public import P.PolynomialDegreeBound_M39842
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

namespace polynomial_degree_bound_4

theorem projective_condition_var_sub {σ : Type} {N L : ℕ} (hN : 2 ≤ N) (i : σ) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ 1) (hn : coefficient_height Q ≤ 1) : projective_point_field_condition N (size L) (MvPolynomial.X i - Q) := by
  have h1 : 1 ≤ size L := Nat.one_le_two_pow
  have h_loc_8305 : coefficient_height (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
    rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      PolynomialSpecialization_2.coefficient_height_monomial_le]
    rfl
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X]
    exact (max_le le_rfl hd).trans h1
  · rw [sub_eq_add_neg]
    refine (PolynomialSpecialization_2.coefficient_height_add_le _ _).trans ?_
    rw [PolynomialSpecialization_2.coefficient_height_neg, h_loc_8305]
    calc 1 + coefficient_height Q ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ size L := Nat.pow_le_pow_right (by omega) h1

theorem sized_int_cast_of_nat_abs_le_one {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (n : ℤ) (hn : n.natAbs ≤ 1) : Sized_1 N L T (n : K) := by
  refine ⟨MvPolynomial.X none - C n, fun h => ?_, projective_condition_var_sub hN none (C n) ?_ ?_, ?_⟩
  · have := congrArg (eval fun _ => (n + 1 : ℤ)) h
    simp at this
  · rw [totalDegree_C]; exact Nat.zero_le 1
  · rw [show (C n : MvPolynomial (Option (Fin s)) ℤ) = monomial 0 n from rfl,
      PolynomialSpecialization_2.coefficient_height_monomial_le]
    exact hn
  · simp

theorem sized_coordinate {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (i : Fin s) : Sized_1 N L T (T i) := by
  classical
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some i), fun h => ?_, projective_condition_var_sub hN none _ ?_ ?_, ?_⟩
  · have := congrArg (eval fun o : Option (Fin s) => if o = none then (1 : ℤ) else 0) h
    simp at this
  · rw [totalDegree_X]
  · rw [show (MvPolynomial.X (some i) : MvPolynomial (Option (Fin s)) ℤ) = monomial (Finsupp.single (some i) 1) 1
      from rfl, PolynomialSpecialization_2.coefficient_height_monomial_le]
    rfl
  · simp

end polynomial_degree_bound_4

open polynomial_degree_bound_4 in
theorem polynomial_degree_upper_bound : polynomial_degree_bound_4 := by
  intro F _ 𝒢 X L hX
  refine ⟨⟨?_, fun a i => ?_⟩, fun i => ⟨𝒢.mem i, sized_coordinate hX 𝒢.T i⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => Derivation.coeFnAddMonoidHom d (𝒢.T j)) hg
    simpa [map_sum, Finset.sum_apply, 𝒢.dual] using this
  · rw [𝒢.dual]
    split_ifs
    · exact ⟨𝒢.z.A.one_mem, by exact_mod_cast sized_int_cast_of_nat_abs_le_one hX 𝒢.T 1 le_rfl⟩
    · exact ⟨𝒢.z.A.zero_mem, by exact_mod_cast sized_int_cast_of_nat_abs_le_one hX 𝒢.T 0 (Nat.zero_le 1)⟩

end w_arith.V.number_field_polynomial_2

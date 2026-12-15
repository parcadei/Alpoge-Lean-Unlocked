module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.FrobeniusDescentSupBound_M26687
public import P.ResidueCongrMul_M65960
public import P.OpLeftInverse_M44294

@[expose] public section

noncomputable section
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem valuation_bound_of_curve_expansion {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.residue_congr_mul (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.residue_congr_mul (pow_ne_zero k ha) ha, ih]
    ring

theorem monomial_row_mul_trunc_apply (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ weighted_atlas_transform.binary_monomial_row (a, 1) e k i - (weighted_atlas_transform.binary_monomial_row (a, 1) n * weighted_atlas_transform.trunc O n e) k i := by
  simp only [weighted_atlas_transform.binary_monomial_row, weighted_atlas_transform.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem padic_scaling_bound {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (blo_104 : Γ.map (weighted_atlas_transform.trunc 𝔽 n e) ≤ H) :
    B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (a, 1) e) (B.disjoint_average_norm_dist_bounds Γ) ≤
      B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (a, 1) n) (B.disjoint_average_norm_dist_bounds H) ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.prime_congruence_1 Γ
  have h1 := B.frobenius_descent_sup_bound (pow_ne_zero n ha) (monomial_row_mul_trunc_apply a e n) hY.1.1 hY.1.2.1
  rw [valuation_bound_of_curve_expansion B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.op_left_inverse]
  apply (B.matrix_descent_galois_connection _).monotone_l
  have trace_bound_of_entry_bounds : toF (𝔽 := 𝔽) (weighted_atlas_transform.trunc O n e) = weighted_atlas_transform.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, weighted_atlas_transform.trunc]
    split_ifs <;> simp
  calc B.frobenius_descent_of_stable (weighted_atlas_transform.trunc O n e) (B.disjoint_average_norm_dist_bounds Γ) ≤ B.disjoint_average_norm_dist_bounds (Γ.map (toF (𝔽 := 𝔽) (weighted_atlas_transform.trunc O n e))) := B.local_subspace_map _ Γ
    _ = B.disjoint_average_norm_dist_bounds (Γ.map (weighted_atlas_transform.trunc 𝔽 n e)) := by rw [trace_bound_of_entry_bounds]
    _ ≤ B.disjoint_average_norm_dist_bounds H := B.disjoint_average_norm_dist_bounds.monotone blo_104

end com_125.Field.PrimeIdealModel

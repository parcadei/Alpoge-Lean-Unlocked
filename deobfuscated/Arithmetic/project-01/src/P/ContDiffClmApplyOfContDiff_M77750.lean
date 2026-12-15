import P.ExistsBoundedRadicalCertificate_M02337
set_option autoImplicit false

open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces_1.centralizes_rational_vector.double_block_equiv
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem con_101 (M : ProjectiveImageCriterion n S) (h : M.ConjugateLinearMultiplicativity) {u v : S} (hu : ∀ i, M.c i u = 0) (wed_100 : ∀ i, M.c i v = 0) (i : Fin n) (g g' : GeneratedDegreeBound n) :
    ⟪M.m (X i * g') v, M.m g u⟫_ℂ = ⟪M.m g' v, M.m (pderiv i g) u⟫_ℂ := by
  have h1 : M.c (.inr i) (M.m g' v) = 0 := (LinearMap.congr_fun (h.cm i g').2.1.eq v).trans (by rw [Module.End.mul_apply, wed_100, map_zero])
  rw [map_mul, M.mass_eq_sum, Module.End.mul_apply, LinearMap.add_apply, h1, add_zero, (M.alg.adj _).symm, ← (h.cm i g).1, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hu, map_zero, sub_zero]

theorem split (α : Fin n →₀ ℕ) (i : Fin n) (h : α i ≠ 0) : ∃ α', α = α' + Finsupp.single i 1 :=
  ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm⟩

theorem compare_compatible_matrix_images (α : Fin n →₀ ℕ) (i : Fin n) : (monomial (α + Finsupp.single i 1) 1 : GeneratedDegreeBound n) = X i * monomial α 1 := by
  rw [monomial_add_single, pow_one, mul_comm]

theorem factorial_mem_prime_of_log_norm_bound (α : Fin n →₀ ℕ) (i : Fin n) :
    ∏ j, (((α + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℂ) = (α + Finsupp.single i 1 : Fin n →₀ ℕ) i * ∏ j, ((α j).factorial : ℂ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

theorem inner_monomial_action (M : ProjectiveImageCriterion n S) (h : M.ConjugateLinearMultiplicativity) {u v : S} (hu : ∀ i, M.c i u = 0) (wed_100 : ∀ i, M.c i v = 0) (k : ℕ) : ∀ α β : Fin n →₀ ℕ, β.degree = k →
    ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ := by
  induction k with
  | zero =>
    intro α β e
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 e
    by_cases z : α = 0
    · simp [z]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 z
      obtain ⟨α', rfl⟩ := split α i hi
      rw [compare_compatible_matrix_images, ← inner_conj_symm, con_101 M h wed_100 hu, ite_eq_right z]
      simp
  | succ k ih =>
    intro α β e
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show β ≠ 0 by rintro rfl; simp at e)
    obtain ⟨β', rfl⟩ := split β i hi
    have e1 : pderiv i (monomial α 1 : GeneratedDegreeBound n) = (α i : ℂ) • monomial (α - Finsupp.single i 1) 1 := by
      rw [pderiv_monomial, smul_monomial, one_mul, smul_eq_mul, mul_one]
    rw [compare_compatible_matrix_images, con_101 M h hu wed_100, e1, map_smul, LinearMap.smul_apply, inner_smul_right, ih _ β' (by simpa using e), ← mul_assoc]
    congr 1
    by_cases z : α i = 0
    · rw [z, Nat.cast_zero, zero_mul, ite_eq_right]
      rintro rfl
      exact hi z
    · obtain ⟨α', rfl⟩ := split α i z
      simp only [add_tsub_cancel_right, add_left_inj, factorial_mem_prime_of_log_norm_bound, mul_ite, mul_zero]

end SmoothHypersurfaces_1.centralizes_rational_vector.double_block_equiv

theorem SmoothHypersurfaces_1.centralizes_rational_vector.finite_condition_of_radial_contraction_1 : SmoothHypersurfaces_1.centralizes_rational_vector.EquivariantRadialContraction → SmoothHypersurfaces_1.centralizes_rational_vector.analytic_integrability_hypothesis := fun h n S _ _ M α β _ _ hu wed_100 => SmoothHypersurfaces_1.centralizes_rational_vector.double_block_equiv.inner_monomial_action M (h n S M) hu wed_100 _ α β rfl

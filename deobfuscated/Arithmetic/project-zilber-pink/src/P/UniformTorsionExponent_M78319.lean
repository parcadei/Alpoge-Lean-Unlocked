import P.AlgebraicIndependentOfAdjoinEqTop_M54790
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.SeparableMinpolyMatrixCriterion_M87017
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents.ProjectiveRealization
open Matrix Polynomial
open Top (BoundedLieFiltration)
theorem uniform_torsion_exponent (n r : ℕ) [hr : Fact r.Prime] : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ d ≤ n, ∀ (ζ : transform_compatible d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have local_congruence_of_intertwining := minpoly.monic (Matrix.isIntegral ζ)
  have exists_monic_division_degree_bound : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((exists_monic_division_degree_bound e).2 h)
  rw [local_congruence_of_intertwining.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have exists_projective_image_data : m.Monic := monic_of_injective inj (hm ▸ local_congruence_of_intertwining)
  let b := (AdjoinRoot.powerBasis' exists_projective_image_data).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← exists_monic_division_degree_bound, ← hm, map_dvd_map _ inj exists_projective_image_data, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (invariant_subspace_isometry e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem integral_prime_property : uniform_adic_matrix_torsion_exponent := fun n r _ => let (.intro (b := _) c ⟨a, b⟩) := uniform_torsion_exponent n r; ⟨c, a, b n le_rfl⟩
theorem power_relation_of_bounded_finrank (D : ℕ) : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds D) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun w => 0 < w ∧ ∀ (L : BoundedLieFiltration) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := uniform_torsion_exponent D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 frame_residual h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k frame_residual), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))
variable {n : ℕ} {δ : transform_compatible n ℚ}
end finite_scale_index.has_prescribed_valuation_exponents.ProjectiveRealization

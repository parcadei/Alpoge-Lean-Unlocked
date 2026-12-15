import P.WeightedNormMulLe_M60893

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : GaloisEquivariantPlaneData k d}

def plane_polynomial_1 (u : GaloisEquivariantPlaneData k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : PairedCoordinateIndices k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem plane_polynomial_eval (u : GaloisEquivariantPlaneData k d) (T : ℂ) : (plane_polynomial_1 u).map (evalRingHom T) = u.F T := by
  simp only [plane_polynomial_1, GaloisEquivariantPlaneData.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem plane_polynomial_eq_sum (u : GaloisEquivariantPlaneData k d) : plane_polynomial_1 u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : PairedCoordinateIndices k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [plane_polynomial_1, sub_eq_add_neg, add_assoc]

private theorem degree_plane_remainder_lt (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : PairedCoordinateIndices k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem plane_polynomial_monic (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) : (plane_polynomial_1 u).Monic := by
  rw [plane_polynomial_eq_sum]
  exact monic_X_pow_add (degree_plane_remainder_lt hk u)

theorem nat_degree_plane_polynomial (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) : (plane_polynomial_1 u).natDegree = k := by
  rw [plane_polynomial_eq_sum, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_plane_remainder_lt hk u

theorem plane_polynomial_monic_and_degree (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (T : ℂ) : (u.F T).Monic := by
  rw [← plane_polynomial_eval]
  exact (plane_polynomial_monic hk u).map _

theorem nat_degree_plane_polynomial_1 (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← plane_polynomial_eval, (plane_polynomial_monic hk u).natDegree_map, nat_degree_plane_polynomial hk]

theorem subst_plane_polynomial (u : GaloisEquivariantPlaneData k d) (φ f : A) : subst φ f (plane_polynomial_1 u) = alg_hom_eq_of_separable_pow u.1 φ f := by
  simp only [subst, plane_polynomial_1, alg_hom_eq_of_separable_pow, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem map_subst_apply (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => apply_aeval_eq_eval x φ q

theorem subst_eq_zero_iff_dvd (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) (hu : alg_hom_eq_of_separable_pow u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ plane_polynomial_1 u ∣ P := by
  have hm := plane_polynomial_monic hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, subst_plane_polynomial, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ plane_polynomial_1 u with hr
  have exists_weighted_homogeneous_monic_relation : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := nat_degree_plane_polynomial hk u
      rw [e, natDegree_one] at this
      omega
    rwa [nat_degree_plane_polynomial hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (plane_polynomial_1 u), map_add, map_mul, subst_plane_polynomial, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ exists_weighted_homogeneous_monic_relation, Finset.sum_range] at h0
  have h1 := (laurent_residue_basis_pow hf).integral_frame_root_estimate (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, coe_aeval_intermediate_field,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

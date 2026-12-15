import P.TripotentPolynomial_M21390
import P.MapNormAdjoinRoot_M33800

namespace w_arith.D
open Polynomial

private theorem tripotent_polynomial_monic : tripotent_polynomial_1.Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem quadratic_nat_degree_1 : tripotent_polynomial_1.natDegree = 2 := natDegree_X_pow_sub_C

private theorem coeff_pderiv_polynomial {K : Type} [Field K] (i : Fin 2) (G : (OrthogonalTripotentDecomposition K)[X]) (n : ℕ) :
    (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  unfold exists_monic_division_degree_bound
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem quadratic_coeff (n : ℕ) : tripotent_polynomial_1.coeff n =
    if n = 2 then 1 else if n = 0 then -(MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6) else 0 := by
  simp only [tripotent_polynomial_1, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | simp_all

private theorem specialize_bivariate_eq_neg_monomial : specialize_bivariate_coeffs_2 tripotent_polynomial_1 1 0 0 = C (-(6 * MvPolynomial.X 0 ^ 5) : OrthogonalTripotentDecomposition ℚ) := by
  ext n : 1
  simp only [specialize_bivariate_coeffs_2, map_one, one_mul, map_zero, zero_mul, add_zero, coeff_pderiv_polynomial, coeff_C, quadratic_coeff]
  split_ifs <;> subst_vars <;> simp_all [Derivation.leibniz_pow]

private theorem specialize_const_eq_sq (c : OrthogonalTripotentDecomposition ℚ) : exists_residue_specialization tripotent_polynomial_1 (C c) = c ^ 2 := by
  unfold exists_residue_specialization
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' tripotent_polynomial_monic).basis, Fintype.card_fin,
    AdjoinRoot.powerBasis'_dim, quadratic_nat_degree_1]

private theorem eval_resultant_derivative_eq_four :
    MvPolynomial.eval ![0, 1] (exists_residue_specialization tripotent_polynomial_1 (derivative tripotent_polynomial_1)) = 4 := by
  unfold exists_residue_specialization
  rw [map_norm_adjoin_root_1 (MvPolynomial.eval ![(0 : ℚ), 1]) tripotent_polynomial_monic]
  have is_unit_of_matrix_base_change : tripotent_polynomial_1.map (MvPolynomial.eval ![(0 : ℚ), 1]) = X ^ 2 - C (-1 : ℚ) := by
    simp [tripotent_polynomial_1]
  have h_loc_4564 : (derivative tripotent_polynomial_1).map (MvPolynomial.eval ![(0 : ℚ), 1]) = C 2 * X := by
    rw [← derivative_map, is_unit_of_matrix_base_change]
    simp
    rw [one_add_one_eq_two]
    exact (map_ofNat C 2).symm
  rw [is_unit_of_matrix_base_change, h_loc_4564]
  have hP : (X ^ 2 - C (-1 : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hP0 : (X ^ 2 - C (-1 : ℚ)) ≠ 0 := hP.ne_zero
  have hdim : (AdjoinRoot.powerBasis hP0).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have scaled_root_bound : Algebra.norm ℚ (AdjoinRoot.root (X ^ 2 - C (-1 : ℚ))) = 1 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP0)
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hP.leadingCoeff, inv_one, map_one, mul_one, hdim] at h
    rw [h]
    simp
  have hfin : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (-1 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hP0).finrank, hdim]
  rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
    scaled_root_bound, hfin]
  norm_num

theorem multivariate_polynomial_estimate_5 : polynomial_substitution_condition_14 := by
  refine ⟨by norm_num, le_rfl, ⟨tripotent_polynomial_monic, quadratic_nat_degree_1, ?_⟩, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · intro i hi
    rw [quadratic_coeff]
    interval_cases i
    · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
      exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 6).sub (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 6)).neg
    · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact MvPolynomial.isHomogeneous_zero (Fin 2) ℚ _
    · rw [ite_eq_left rfl]
      exact MvPolynomial.isHomogeneous_one (Fin 2) ℚ
  ·
    set Alg_100 := AlgebraicClosure ℚ
    have hG : tripotent_polynomial_1.map (MvPolynomial.map (algebraMap ℚ Alg_100)) =
        X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) Alg_100)) := by
      simp [tripotent_polynomial_1]
    rw [hG]
    have h_monic_17 : (X ^ 2 - C ((MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) Alg_100))).Monic :=
      monic_X_pow_sub_C _ two_ne_zero
    by_contra hn
    obtain ⟨c₁, c₂, h0, h1⟩ := (h_monic_17.not_irreducible_iff_exists_add_mul_eq_coeff natDegree_X_pow_sub_C).1 hn
    simp only [coeff_sub, coeff_X_pow, coeff_C] at h0 h1
    norm_num at h0 h1
    have hc : c₂ = -c₁ := by linear_combination -h1
    subst hc
    have hsq : (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) Alg_100) = c₁ * c₁ := by
      linear_combination -h0
    let ψ : MvPolynomial (Fin 2) Alg_100 →+* Alg_100[X] := (MvPolynomial.aeval (![X, 1] : Fin 2 → Alg_100[X])).toRingHom
    have hψ := congrArg ψ hsq
    simp only [map_sub, map_pow, map_mul] at hψ
    have h_loc_24386 : ψ (MvPolynomial.X 0) = X := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
    rw [h_loc_24386, hX1, one_pow] at hψ
    have finite_place_sum_of_projective_image : Squarefree (X ^ 6 - C (1 : Alg_100)) :=
      (separable_X_pow_sub_C (1 : Alg_100) (by norm_num) one_ne_zero).squarefree
    have hu : IsUnit (ψ c₁) := finite_place_sum_of_projective_image _ ⟨1, by rw [map_one, ← hψ, mul_one]⟩
    have exists_weighted_homogeneous_monic_relation := natDegree_eq_zero_of_isUnit (hψ ▸ hu.mul hu : IsUnit (X ^ 6 - (1 : Alg_100[X])))
    rw [← map_one C, natDegree_X_pow_sub_C] at exists_weighted_homogeneous_monic_relation
    exact absurd exists_weighted_homogeneous_monic_relation (by norm_num)
  ·
    intro h hΔ hΦ
    rw [specialize_bivariate_eq_neg_monomial, specialize_const_eq_sq] at hΦ
    have h_analytic_55 : h ∣ MvPolynomial.X 0 ^ 10 := by
      have h_loc_21707 : (-(6 * MvPolynomial.X 0 ^ 5) : OrthogonalTripotentDecomposition ℚ) ^ 2 = MvPolynomial.C (36 : ℚ) * MvPolynomial.X 0 ^ 10 := by
        rw [map_ofNat]; ring
      rw [h_loc_21707] at hΦ
      have h_loc_22846 : IsUnit (MvPolynomial.C (36 : ℚ) : OrthogonalTripotentDecomposition ℚ) :=
        IsUnit.of_mul_eq_one (MvPolynomial.C (1 / 36 : ℚ)) (by rw [← map_mul]; norm_num)
      exact (h_loc_22846.dvd_mul_left).1 hΦ
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow MvPolynomial.X_prime 10).1 h_analytic_55
    have log_height_linear_family : h ≠ 0 := by
      rintro rfl
      have := zero_dvd_iff.1 h_analytic_55
      exact pow_ne_zero 10 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have exists_weighted_homogeneous_monic_relation : h.totalDegree + (u : OrthogonalTripotentDecomposition ℚ).totalDegree = 0 := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain log_height_linear_family u.ne_zero, hu, pow_zero,
          MvPolynomial.totalDegree_one]
      omega
    · exfalso
      have hX : (MvPolynomial.X 0 : OrthogonalTripotentDecomposition ℚ) ∣ exists_residue_specialization tripotent_polynomial_1 (derivative tripotent_polynomial_1) := by
        refine dvd_trans ?_ hΔ
        refine ⟨MvPolynomial.X 0 ^ (i - 1) * ((u⁻¹ : (OrthogonalTripotentDecomposition ℚ)ˣ) : OrthogonalTripotentDecomposition ℚ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, ← hu, mul_assoc, Units.mul_inv, mul_one]
      have := map_dvd (MvPolynomial.eval ![(0 : ℚ), 1]) hX
      rw [eval_resultant_derivative_eq_four] at this
      simp at this

end w_arith.D

import P.ModelLiftingPrinciples_M45104

noncomputable section

open Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7

private def paired_coordinate_univariate_polynomial (k : ℕ) : (MvPolynomial (Option (PairedCoordinateIndices k)) ℤ)[X] :=
  X ^ k - C (MvPolynomial.X none ^ (k + 1)) +
    ∑ p : PairedCoordinateIndices k, C (MvPolynomial.X (some p) * MvPolynomial.X none ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem universal_polynomial_map_eq_specialization {k d : ℕ} (u : GaloisEquivariantPlaneData k d) (T : ℂ) :
    (paired_coordinate_univariate_polynomial k).map
      (MvPolynomial.aeval (R := ℤ) (fun o : Option (PairedCoordinateIndices k) => o.elim T u.1)).toRingHom = u.F T := by
  simp [paired_coordinate_univariate_polynomial, GaloisEquivariantPlaneData.F, Polynomial.map_sum]

private theorem monic_and_nat_degree_plane_polynomial {k d : ℕ} (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : PairedCoordinateIndices k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k : ℂ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) +
      ∑ p : PairedCoordinateIndices k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [GaloisEquivariantPlaneData.F]; ring
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left hq, by rw [natDegree_add_eq_left_of_degree_lt hq, natDegree_X_pow]⟩

private theorem resultant_derivative_ne_zero_iff_separable_1 {f : ℂ[X]} {k : ℕ} (hf : f.Monic)
    (hk : f.natDegree = k) : resultant f (derivative f) k (k - 1) ≠ 0 ↔ f.Separable := by
  subst hk
  rw [← natDegree_derivative f, Ne, resultant_eq_zero_iff, separable_def]
  have := hf.ne_zero
  tauto

theorem plane_polynomial_specialization_principle : meromorphic_continuation_property := by
  intro k hk
  refine ⟨resultant (paired_coordinate_univariate_polynomial k) (derivative (paired_coordinate_univariate_polynomial k)) k (k - 1),
    fun d u T => ?_⟩
  obtain ⟨hm, exists_weighted_homogeneous_monic_relation⟩ := monic_and_nat_degree_plane_polynomial hk u T
  rw [← resultant_derivative_ne_zero_iff_separable_1 hm exists_weighted_homogeneous_monic_relation, ← universal_polynomial_map_eq_specialization u T, derivative_map,
    resultant_map_map]
  rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7

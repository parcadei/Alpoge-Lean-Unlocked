module
public import P.BoundedIntegralPolynomialData_M76093

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial

variable {K β : Type} [Field K] [Fintype β]

private def mul_inv_leading_coeff (f : Polynomial K) : Polynomial K := f * Polynomial.C f.leadingCoeff⁻¹

private theorem polynomial_factor_dvd {f : Polynomial K} (hf : f ≠ 0) : mul_inv_leading_coeff f ∣ f :=
  ⟨Polynomial.C f.leadingCoeff, by
    rw [mul_inv_leading_coeff, mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hf), Polynomial.C_1, mul_one]⟩

private def coordinate_linear_map (ν : β → Polynomial K) (b : β) : Polynomial K →ₗ[K] MvPolynomial β K :=
  (Polynomial.aeval (X b : MvPolynomial β K)).toLinearMap ∘ₗ
    Polynomial.modByMonicHom (mul_inv_leading_coeff (ν b))

private def polynomial_substitution_map (ν : β → Polynomial K) : MvPolynomial β K →ₗ[K] MvPolynomial β K :=
  (basisMonomials β K).constr K fun α => ∏ b, coordinate_linear_map ν b (Polynomial.X ^ α b)

private theorem monomial_eq_product_of_powers (ν : β → Polynomial K) (α : β →₀ ℕ) (c : K) :
    polynomial_substitution_map ν (monomial α c) = c • ∏ b, coordinate_linear_map ν b (Polynomial.X ^ α b) := by
  have h : monomial α c = c • basisMonomials β K α := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, polynomial_substitution_map, Module.Basis.constr_basis]

private theorem polynomial_product_expansion [DecidableEq β] (ν : β → Polynomial K)
    (α : β →₀ ℕ) (c : K) (b : β) (f : Polynomial K) :
    polynomial_substitution_map ν (monomial α c * Polynomial.aeval (X b) f) =
      c • (coordinate_linear_map ν b (Polynomial.X ^ α b * f) *
        ∏ b' ∈ Finset.univ.erase b, coordinate_linear_map ν b' (Polynomial.X ^ α b')) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, mul_add, map_add, hf, hg, mul_add, map_add, add_mul, smul_add]
  | monomial n a =>
    have hm : monomial α c * Polynomial.aeval (X b : MvPolynomial β K) (Polynomial.monomial n a) =
        monomial (α + Finsupp.single b n) (c * a) := by
      rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, mul_one,
        monomial_mul_monomial]
    rw [hm, monomial_eq_product_of_powers, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
      ← Polynomial.smul_X_eq_monomial, mul_smul_comm, ← pow_add, map_smul, Finsupp.add_apply,
      Finsupp.single_eq_same, smul_mul_assoc, mul_smul]
    congr 3
    refine Finset.prod_congr rfl fun b' hb' => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hb'), add_zero]

theorem multivariate_polynomial_relation_4 : polynomial_specialization_condition_2 := by
  intro K β _ _ ν r hr exists_weighted_homogeneous_monic_relation
  classical
  have hν : ∀ b, ν b ≠ 0 := fun b h => by simpa [h] using exists_weighted_homogeneous_monic_relation b
  have hmonic : ∀ b, (mul_inv_leading_coeff (ν b)).Monic :=
    fun b => Polynomial.monic_mul_leadingCoeff_inv (hν b)
  have h_loc_5765 : ∀ b g, polynomial_substitution_map ν (g * Polynomial.aeval (X b) (ν b)) = 0 := by
    intro b g
    induction g using MvPolynomial.induction_on' with
    | monomial α c =>
      have h0 : Polynomial.X ^ α b * ν b %ₘ mul_inv_leading_coeff (ν b) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd (hmonic b)).2
          (dvd_mul_of_dvd_right (polynomial_factor_dvd (hν b)) _)
      rw [polynomial_product_expansion, coordinate_linear_map, LinearMap.comp_apply,
        Polynomial.modByMonicHom_apply, h0, map_zero, zero_mul, smul_zero]
    | add f g hf hg => rw [add_mul, map_add, hf, hg, add_zero]
  have hfix : polynomial_substitution_map ν r = r := by
    conv_lhs => rw [r.as_sum]
    conv_rhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hX : ∀ b, coordinate_linear_map ν b (Polynomial.X ^ α b) = X b ^ α b := fun b => by
      have hlt : (Polynomial.X ^ α b : Polynomial K).degree < (mul_inv_leading_coeff (ν b)).degree := by
        rw [mul_inv_leading_coeff, Polynomial.degree_mul_leadingCoeff_inv _ (hν b),
          Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree (hν b), Nat.cast_lt]
        exact (monomial_le_degreeOf b hα).trans_lt (exists_weighted_homogeneous_monic_relation b)
      rw [coordinate_linear_map, LinearMap.comp_apply, Polynomial.modByMonicHom_apply,
        (Polynomial.modByMonic_eq_self_iff (hmonic b)).2 hlt, AlgHom.toLinearMap_apply, map_pow,
        Polynomial.aeval_X]
    simp_rw [monomial_eq_product_of_powers, hX]
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, smul_eq_C_mul]
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
  rw [← hfix, ← hc, map_sum]
  exact Finset.sum_eq_zero fun b _ => h_loc_5765 b (c b)

end w_arith.scalar_extension_condition_1.EffectiveForm_1

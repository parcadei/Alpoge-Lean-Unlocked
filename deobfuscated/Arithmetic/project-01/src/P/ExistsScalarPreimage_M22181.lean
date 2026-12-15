module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Dual MvPolynomial

namespace IntegralCoefficients

variable [Algebra base_field ℂ]

theorem exists_scalar_preimage (σ : ℂ ≃+* ℂ) (x : base_field) :
    ∃ c : base_field, algebraMap base_field ℂ c = σ (algebraMap base_field ℂ x) := by
  set z := σ (algebraMap base_field ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral base_field z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ base_field ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly base_field z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly base_field z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible base_field (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly base_field z) = 0 := minpoly.aeval base_field z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly base_field z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end IntegralCoefficients

public theorem galois_theta_forms : GaloisThetaForms := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => IntegralCoefficients.exists_scalar_preimage (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => IntegralCoefficients.exists_scalar_preimage (τ r) (θ' j)
  have h_loc_16134 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap base_field ℂ).injective
    have hsum : algebraMap base_field ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap base_field ℂ (θ j)) * algebraMap base_field ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) base_field := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) base_field →ₐ[base_field] MvPolynomial (R × I) base_field :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id base_field _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h_loc_16134]
    simp
  have hY : AlgebraicIndependent base_field Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have is_unit_of_matrix_base_change := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert is_unit_of_matrix_base_change using 1
  ext a
  simp [Y, map_sum, hc]

end w_arith.AbelianHeights_1.RelativeForm_1

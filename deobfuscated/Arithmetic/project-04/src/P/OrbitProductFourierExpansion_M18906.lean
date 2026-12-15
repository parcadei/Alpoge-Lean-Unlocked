module
public import P.FourierExpansionProgression_M69474
public import P.ProdFourierLinearFactors_M64852

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

theorem orbit_product_fourier_expansion {ι : Type*} {N A l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (s : Finset ι) {F : ι → ℍ → ℂ} {c : ι → ℕ → ℂ}
    (hF : ∀ i ∈ s, fourier_expansion_condition N (l * A) (F i) (c i))
    (τ : ℍ) :
    ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
        MvPolynomial.C (F i (ofComplex (((τ : ℂ) + N * (j : ℕ)) / l)))) =
      (MvPolynomial.optionEquivLeft ℂ ι).symm
        (parameter_matrix_1 l (MvPolynomial.C (Function.Periodic.qParam N τ)) fun r =>
          ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (modular_series_value N A l r (c i) τ)).charpoly := by
  set e := MvPolynomial.optionEquivLeft ℂ ι
  set x : ℂ := Function.Periodic.qParam (l * N) τ with h_arg_1444
  have hx : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxl : x ^ l = Function.Periodic.qParam N τ := by
    simp only [h_arg_1444, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hC : (MvPolynomial.C (x ^ l) : MvPolynomial ι ℂ) = algebraMap ℂ (MvPolynomial ι ℂ) (x ^ l) :=
    rfl
  rw [AlgEquiv.eq_symm_apply, ← hxl, hC,
    ← prod_fourier_linear_factors hl hx, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [map_sub, map_sum, map_mul, e, MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_C]
  simp only [← Polynomial.C_mul, ← map_sum]
  congr 2
  simp only [Finset.smul_sum, MvPolynomial.smul_eq_C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hF i hi).fourier_sum_by_residue hN hl τ (j : ℕ), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.C_mul, MvPolynomial.C_pow]
  ring

end Corollaries_1

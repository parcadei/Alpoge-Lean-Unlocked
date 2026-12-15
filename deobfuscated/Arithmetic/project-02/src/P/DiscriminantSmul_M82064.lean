import P.ModelLiftingPrinciples_M83199

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.EtalePolynomialChart
open Genus_1

theorem discriminant_smul_1 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : ternary_form_condition δ Δ) {K : Type} [Field K]
    (a : K) (G : CommonFormallyEtaleHypersurfaceChart K) : value_1 Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * value_1 Δ G := by
  unfold value_1
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← exists_weighted_homogeneous_monic_relation]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem discriminant_ne_zero_of_smooth {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : ternary_form_condition δ Δ)
    {K : Type} [Field K] [CharZero K] (G : CommonFormallyEtaleHypersurfaceChart K) (hG : G.IsHomogeneous δ) (hs : IsSmoothForm_1 G) :
    value_1 Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have is_unit_of_matrix_base_change : value_1 Δ (map (algebraMap K L) G) = algebraMap K L (value_1 Δ G) := by
    unfold value_1
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, h_loc_14348⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [is_unit_of_matrix_base_change, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun h_loc_14348 i
    simp only [prime_factors_at_chart, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have prime_bound_le : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left prime_bound_le

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.EtalePolynomialChart

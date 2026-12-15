module
public import P.FgAdjoinAndIsTranscendenceBasis_M20980
public import P.CoeffSwapCoeff_M35508
public import P.PlaneInterpolationBound_M82382
public import P.ScalarExtensionTernaryMap_M53012

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {E : F[X][Y]}
  (hE : PlaneFunctionFieldPresentation x y E) (h_mem_2178 : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b)
include hG hE h_mem_2178

omit hG hE h_mem_2178 in
private theorem approximation_bound_deriv_self_div (d : Derivation F K K) (n : ℕ) :
    algebraic_approximation_bound F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact algebraic_approximation_bound.exists_bounded_local_ideal_expansion
  · rw [div_self h0]
    exact algebraic_approximation_bound.tendsto_of_flat_valuation_transfer

omit hG hE h_mem_2178 [NumberField F] in
private theorem deriv_aeval_aeval_div (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (polynomial_family_transform R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [derivation_bivariate_aeval, add_div, mul_div_assoc, mul_div_assoc]

omit hE h_mem_2178 in
private theorem approximation_bound_deriv_aeval (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size R ≤ G^[j] b) (hy : algebraic_approximation_bound F J x y (G^[j + 18] b) (d y / d x)) :
    algebraic_approximation_bound F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [deriv_aeval_aeval_div]
  have h_le_3251 : algebraic_approximation_bound F J x y (G^[j + 18] b) (aevalAeval x y (polynomial_family_transform R)) :=
    algebraic_approximation_bound.eval (hG.up ((field_weight_filtration F J).transform_size_le_iterate hG hR) (by omega))
  have h_loc_1717 : algebraic_approximation_bound F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    algebraic_approximation_bound.eval (hG.up ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hR) (by omega))
  exact algebraic_approximation_bound.add hG (algebraic_approximation_bound.mul hG h_le_3251 (approximation_bound_deriv_self_div d _))
    (algebraic_approximation_bound.mul hG h_loc_1717 hy)

theorem PlaneFunctionFieldPresentation.approximation_bound_normalized_deriv (d : Derivation F K K) {w : K}
    (hw : algebraic_approximation_bound F J x y (G^[i] b) w) : algebraic_approximation_bound F J x y (G^[i + 26] b) (d w / d x) := by
  have h_loc_17103 : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.eq_zero_of_degree_lt_and_eval_zero (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.nat_degree_pos_of_irreducible_dvd_monic.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (polynomial_family_transform E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := derivation_bivariate_aeval d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (polynomial_family_transform E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (polynomial_family_transform E) := mul_div_cancel₀ _ h_loc_17103
    have h3 : d y = -(aevalAeval x y (polynomial_family_transform E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ h_loc_17103
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have h_loc_16937 : algebraic_approximation_bound F J x y (G^[i + 16] b) (aevalAeval x y (polynomial_family_transform E)) :=
    algebraic_approximation_bound.eval ((field_weight_filtration F J).transform_size_le_iterate hG h_mem_2178)
  have h_loc_10996 : algebraic_approximation_bound F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    algebraic_approximation_bound.eval (hG.up ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG h_mem_2178) (by omega))
  have hy : algebraic_approximation_bound F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact algebraic_approximation_bound.mul hG (algebraic_approximation_bound.exi_106 (algebraic_approximation_bound.hol_100 hG h_loc_16937 h_loc_10996))
      (approximation_bound_deriv_self_div d _)
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, h_arg_6962⟩ := hw
  have hw' : algebraic_approximation_bound F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, h_ne_zero_368, h_arg_6962⟩
  have hdP := approximation_bound_deriv_aeval hG d hP hy
  have h_loc_1230 := approximation_bound_deriv_aeval hG d hQ hy
  have hlo_102 : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff h_ne_zero_368, ← h_arg_6962, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlo_102]
  have hsub := algebraic_approximation_bound.fg_adjoin_and_is_transcendence_basis hG (hdP.up hG (j := i + 21) (by omega)) (algebraic_approximation_bound.mul hG (hw'.up hG (j := i + 20) (by omega)) h_loc_1230)
  have hQs : algebraic_approximation_bound F J x y (G^[i] b) (aevalAeval x y Q) := algebraic_approximation_bound.eval hQ
  exact (algebraic_approximation_bound.hol_100 hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end w_arith.scalar_extension_condition_1

module
public import P.RestrictModel_M43522
public import P.LogQuadraticBound_M64423
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.ExistsMarkedCurveFamily_M13905
public import P.EvalMemComplexityFiltration_M64247
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.SubspaceBoundOfTrivialKernel_M29584

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

section projective_valuation_matrix_condition
open Polynomial

theorem projective_representative_ne_zero {K : Type} [Field K] (s : OnePoint K) : field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [field_range_le_of_ratios_generate]
  | coe a => simp [field_range_le_of_ratios_generate]

theorem coeff_matrix_linear {K : Type} [Field K] (α β : K) (n : ℕ) :
    rectangular_polynomial_matrix (C α * X + C β) n (n + 1) = linear_form_mul_matrix α β n := by
  ext i j
  simp only [rectangular_polynomial_matrix, linear_form_mul_matrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem IsSaturated_1.map_coeff_matrix_prod_linear {K : Type} [Field K] {N : Fin_101.{0} K} {a : Inv_100 N} (h : a.IsSaturated_1) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).exi_108 (rectangular_polynomial_matrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).exi_108 (rectangular_polynomial_matrix (1 : K[X]) e e) = a e
    rw [PolynomialMatrixAction.coefficient_matrix_one_diag, int_102.Sub.comap_valuation_eq_one_iff_3]
  | succ m ih =>
    intro l hl e
    have exists_weighted_homogeneous_monic_relation : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (MatrixPolynomials.linear_factor_product_of_prod (fun i : Fin m => l i.succ) fun i => hl _).minpoly_nat_degree_le_of_size
      omega
    rw [Fin.prod_univ_succ, ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ exists_weighted_homogeneous_monic_relation, ← int_102.Sub.matrix_pullback_comp]
    show ((a (e + m + 1)).exi_108 (rectangular_polynomial_matrix (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).exi_108 _ = a e
    rw [coeff_matrix_linear, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem IsSaturated_1.transform_eq_self_of_saturated {K : Type} [Field K] {N : Fin_101.{0} K} {a : Inv_100 N} (h : a.IsSaturated_1) : a.transform_siegel_family = a := by
  funext e
  refine le_antisymm ?_ (MatrixPolynomials.le_transform_siegel_family a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (IsSaturated_1.map_coeff_matrix_prod_linear h m l hl e).le


theorem polynomial_image_of_degree_bound {K : Type} [Field K] {N : Fin_101.{0} K} {a : Inv_100 N} (h : a.divisor_degree_bound) {ρ : ℝ}
    (hlg : ∀ e : ℕ, Fin_101.eta_100 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (M := N) ((a e).map (binary_monomial_row p e)) ≤ ρ := by
  set L := Fin_101.eta_100 (M := N) ((a e).map (binary_monomial_row p e))
  have step : ∀ j : ℕ, Fin_101.eta_100 (a (e + j)) + L ≤ Fin_101.eta_100 (a (e + j + 1)) := by
    intro j
    have h1 := MatrixPolynomials.bounded_multiplier_invariant (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) (e + j)) :=
      int_102.Sub.map_le_iff_le_comap_2.1 (h _ _ _)
    have h3 : (a e).map (binary_monomial_row p e) ≤ (a (e + j + 1)).map (binary_monomial_row p (e + j + 1)) :=
      MatrixPolynomials.eval_mem_complexity_filtration_1 h hp (by omega)
    have h4 := Fin_101.ratio_multiplier_mono h2
    have h5 := Fin_101.ratio_multiplier_mono h3
    linarith
  have ind : ∀ j : ℕ, j * L + Fin_101.eta_100 (a e) ≤ Fin_101.eta_100 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : Fin_101.eta_100 (a (e + (j + 1))) = Fin_101.eta_100 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := Fin_101.subspace_measure_nonneg_1 (a e)
    push_cast at *
    linarith
  by_contra hc
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end projective_valuation_matrix_condition


namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem reduction_bot_1 {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := Fin_101.subspace_measure_strict_mono hlt
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero] at h
  exact lt_irrefl _ h

theorem reduce_matrix_map_le {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.exi_108 (toF t)) ≤ (Z.red S).exi_108 (t.map ι) :=
  int_102.Sub.map_le_iff_le_comap_2.1 ((Z.relation_bound_map_int_matrix t _).trans (Z.red.monotone (int_102.Sub.map_le_iff_le_comap_2.2 le_rfl)))

theorem reduce_sum_submodules {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (deriv_eq_sum_of_weighted_sum U) = deriv_eq_sum_of_weighted_sum fun j => Z.red (U j) := by
  classical
  have hle : Z.red (deriv_eq_sum_of_weighted_sum U) ≤ deriv_eq_sum_of_weighted_sum fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : prime_field_alg_closure P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.reduce_matrix_map_le t (U j)
    rw [ht, ht'] at this
    exact this
  refine PolynomialMatrixAction.eq_of_rank_le hle (le_of_eq ?_)
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, rank_direct_sum_eq_sum, rank_direct_sum_eq_sum]
  exact Finset.sum_congr rfl fun j _ => Z.eventually_exists_bounded_ratio_multiplier_1 _

theorem model_transform_bounds {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    (Z.restrict_model 𝔟).polynomial_measure_principle ∧ (Z.restrict_model 𝔟).exi_111 = 𝔟.exi_111 ∧ (Z.restrict_model 𝔟).coefficient_bound_of_algebraic_independence ≤ 𝔟.coefficient_bound_of_algebraic_independence ∧
      ∀ e, Z.restrict_siegel_family 𝔟 e ≤ (Z.restrict_model 𝔟).b e := by
  have h0 : Fin_101.eta_100 (𝔟.b 0) = 0 := MatrixPolynomials.subspace_weight_empty_eq_zero _
  have hle : ∀ e : ℕ, Fin_101.eta_100 (Z.restrict_siegel_family 𝔟 e) ≤ e * 𝔟.exi_111 := by
    intro e
    have := 𝔟.rank_difference_bound (Nat.zero_le e)
    simp only [restrict_siegel_family, Z.eventually_exists_bounded_ratio_multiplier_1]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have exi_115 : ∀ s e, Fin_101.eta_100 (M := R) ((Z.restrict_siegel_family 𝔟 e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ 𝔟.exi_111 :=
    fun s e => polynomial_image_of_degree_bound (Z.restricted_family_degree_bound 𝔟) hle (projective_representative_ne_zero s) e
  have hlg : ∀ e : ℕ, e * 𝔟.exi_111 - 𝔟.coefficient_bound_of_algebraic_independence ≤ Fin_101.eta_100 (Z.restrict_siegel_family 𝔟 e) := by
    intro e
    simp only [restrict_siegel_family, Z.eventually_exists_bounded_ratio_multiplier_1]
    have := le_ciSup h e
    unfold SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedSiegelFamilyData.gen_mem_filtration (Z.restricted_family_degree_bound 𝔟) 𝔟.exi_111 𝔟.coefficient_bound_of_algebraic_independence exi_115 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem restrict_model_mono {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) : Z.restrict_model 𝔟 ≤ Z.restrict_model h_loc_9128 := by
  rw [SaturatedSiegelFamilyData.le_iff_pointwise]
  intro e
  show (Z.restrict_siegel_family 𝔟).transform_siegel_family e ≤ (Z.restrict_siegel_family h_loc_9128).transform_siegel_family e
  rw [MatrixPolynomials.transform_eq_supremum_family, MatrixPolynomials.transform_eq_supremum_family]
  refine iSup_mono fun x => ?_
  exact int_102.Sub.monotone_setoid_comap _ (Z.red.monotone (SaturatedSiegelFamilyData.le_iff_pointwise.1 h _))

theorem restrict_model_const (S : M.Sub Unit) : Z.restrict_model (SaturatedSiegelFamilyData.const S) = SaturatedSiegelFamilyData.const (Z.red S) := by
  have extended_function_family : Z.restrict_siegel_family (SaturatedSiegelFamilyData.const S) = (SaturatedSiegelFamilyData.const (Z.red S)).b := by
    funext e
    exact Z.reduce_sum_submodules _
  apply SaturatedSiegelFamilyData.ext
  show (Z.restrict_siegel_family (SaturatedSiegelFamilyData.const S)).transform_siegel_family = _
  rw [extended_function_family]
  exact IsSaturated_1.transform_eq_self_of_saturated (SaturatedSiegelFamilyData.const (Z.red S)).sat

end GradedCoefficientSystem

end com_125.Field

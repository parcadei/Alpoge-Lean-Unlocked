import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.SumMapProductsFactor_M05466
import P.PolynomialNormMulLe_M72770
import P.ExistsEmbeddingOfDvdDiscr_M95921
import P.BoundedLatticePairs_M71648
import P.StableUnderFiberExtension_M15053
import P.LargeDegreePowerBounds_M42878

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.DedekindPolynomial

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

theorem twice_valuation_degree_le_pow (δ : ℕ) (hδ : 1024 ≤ δ) : scaled_adjoint_representation_bound δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : scaled_adjoint_representation_bound δ ≤ δ ^ 14 := by
    unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc scaled_adjoint_representation_bound δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := pow_add_pow_le_pow (by omega) (by      norm_num) (by norm_num)

theorem factorial_unit_bound_le (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial LocalScaleSystem) (h_loc_1758 : N.natDegree ≤ scaled_adjoint_representation_bound δ)
    (h_loc_11437 : ∀ i, coefficient_complexity (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    exists_factorial_unit_bound N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [complexity_eq_sum_of_support_subset_2 N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_loc_11437 i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (pow_add_pow_le_pow h2 (by norm_num) (by norm_num))
    exact tensor_sum_mem_of_mul_left h2 le_rfl (pow_le_double_pow h1 (le_two_pow_of_le_pow this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact tensor_sum_mem_of_mul_left h2 (le_two_pow_of_le_pow ((Nat.succ_le_succ h_loc_1758).trans (twice_valuation_degree_le_pow δ hδ))) hB (by norm_num) (by norm_num)

theorem cubic_splitting_bound (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + valuation_degree_cutoff δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (pow_add_pow_le_pow (by omega) (by norm_num) (by norm_num))

theorem local_scale_complexity_le (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → LocalScaleSystem) (h_le_3175 : ∀ i, coefficient_complexity (lam i) ≤ 2 ^ (δ ^ 2)) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem)
    (h_loc_1758 : N.natDegree ≤ scaled_adjoint_representation_bound δ)
    (h_loc_11437 : ∀ i, coefficient_complexity (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : subset_polynomial.natDegree ≤ δ ^ 43)
    (h_mem_1963 : ∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), coefficient_complexity (subset_polynomial.coeff n) ≤ 2 ^ (δ ^ 892))
    (h_le_4205 : coefficient_complexity α ≤ 2 ^ (δ ^ 1530)) (h_loc_13390 : coefficient_complexity β' ≤ 2 ^ (δ ^ 1530)) :
    exists_factorial_unit_bound (local_scale_polynomial_1 lam (valuation_degree_cutoff δ) T' c N subset_polynomial α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + valuation_degree_cutoff δ with h_arg_14208
  have hT := cubic_splitting_bound δ T' hδ hT'
  have pol_110 : 1 ≤ T := by
    have : 1 ≤ valuation_degree_cutoff δ := Nat.one_le_pow _ _ (by omega)
    omega
  have h_loc_18273 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := exists_factorial_unit_bound (local_scale_polynomial (valuation_degree_cutoff δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have h_le_8345 := (local_scale_substitution_bound lam _ hM h_le_3175 (valuation_degree_cutoff δ) T c).trans (Nat.le_succ _)
  refine (local_scale_auxiliary_bound lam (valuation_degree_cutoff δ) T' c N subset_polynomial α β' P (by omega) h_le_8345).trans ?_
  have h_finite_34 : T.factorial ≤ 2 ^ δ ^ 1348 := factorial_le_double_power h1 hT
  have hμf : (valuation_degree_cutoff δ).factorial ≤ 2 ^ δ ^ 56 := factorial_le_double_power h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact pow_le_double_pow h1 (le_two_pow_of_le_pow this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have h_loc_18083 : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← h_loc_18273]; exact Nat.mul_le_mul (by omega) hT
    exact pow_le_double_pow h1 (le_two_pow_of_le_pow this) hT (by norm_num)
  have h_le_3293 : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine le_two_pow_of_le_pow ?_
    rw [← h_loc_18273]; nlinarith
  have h_loc_10984 : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← h_loc_18273]; exact Nat.mul_le_mul (by omega) hT
    exact pow_le_double_pow h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (valuation_degree_cutoff δ).factorial ≤ 2 ^ δ ^ 57 := tensor_sum_mem_of_mul_left h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (valuation_degree_cutoff δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    tensor_sum_mem_of_mul_left h2 hb1 h_finite_34 (by norm_num) (by norm_num)
  have h_mem_2364 : (c + 1) ^ 3 * (valuation_degree_cutoff δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    tensor_sum_mem_of_mul_left h2 hb2 h_loc_18083 (by norm_num) (by norm_num)
  have hb : exists_factorial_unit_bound (local_scale_polynomial (valuation_degree_cutoff δ) T c) ≤ 2 ^ δ ^ 1351 := (local_scale_factorial_bound _ _ _).trans
    (tensor_sum_mem_of_mul_left h2 h_le_3293 h_mem_2364 (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    period_uniformization_trans h2 (tensor_sum_mem_of_mul_left (e := 1352) h2 hb h_loc_10984 (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have h_loc_6280 : P ^ subset_polynomial.natDegree ≤ 2 ^ δ ^ 1396 := pow_le_double_pow h1 hPb hk (by norm_num)
  have h_mem_1604 : T.factorial ^ subset_polynomial.natDegree ≤ 2 ^ δ ^ 1391 := pow_le_double_pow h1 h_finite_34 hk (by norm_num)
  have hN := factorial_unit_bound_le δ hδ N h_loc_1758 h_loc_11437
  have f1 : T.factorial ^ subset_polynomial.natDegree * coefficient_complexity α ≤ 2 ^ δ ^ 1531 := tensor_sum_mem_of_mul_left h2 h_mem_1604 h_le_4205 (by norm_num) (by norm_num)
  have f2 : T.factorial ^ subset_polynomial.natDegree * coefficient_complexity α * exists_factorial_unit_bound N ≤ 2 ^ δ ^ 1532 :=
    tensor_sum_mem_of_mul_left h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), coefficient_complexity (subset_polynomial.coeff n)) * T.factorial ^ subset_polynomial.natDegree ≤
      2 ^ δ ^ 1392 := tensor_sum_mem_of_mul_left h2 h_mem_1963 h_mem_1604 (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), coefficient_complexity (subset_polynomial.coeff n)) * T.factorial ^ subset_polynomial.natDegree *
      P ^ subset_polynomial.natDegree ≤ 2 ^ δ ^ 1397 := tensor_sum_mem_of_mul_left h2 g1 h_loc_6280 (by norm_num) (by norm_num)
  have lift_compatibility_of_intertwining := tensor_sum_mem_of_mul_left h2 h_loc_13390 g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact period_uniformization_trans h2 f2 lift_compatibility_of_intertwining (by norm_num) (by norm_num)

theorem finite_place_local_scale_bound {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (h_loc_41 : Fin 10 → F) (h_loc_22405 : ∀ i, Core.finite_place_absolute_value p (h_loc_41 i) ≤ 1) (t : F) (ht : Core.finite_place_absolute_value p t ≤ 1) (T' : ℕ)
    (h_loc_9043 : LocalScaleSystem) (Rel A : Fin 10 → Polynomial LocalScaleSystem) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C h_loc_9043 - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.finite_place_absolute_value p (((Rel j).map (ev h_loc_41)).eval t) ≤ Core.finite_place_absolute_value p t ^ T') :
    Core.finite_place_absolute_value p (aeval h_loc_41 h_loc_9043) ≤ Core.finite_place_absolute_value p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev h_loc_41)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval h_loc_41 h_loc_9043 = ∑ j ∈ s, ((A j).map (ev h_loc_41)).eval t * ((Rel j).map (ev h_loc_41)).eval t +
      t ^ T' * (Q.map (ev h_loc_41)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.finite_place_absolute_value p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine finite_place_sum_le_1 p _ _ _ hpos fun j hj => ?_
    rw [finite_place_absolute_value_mul]
    have ha : Core.finite_place_absolute_value p (((A j).map (ev h_loc_41)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact eval_integral_norm_le_one p h_loc_41 h_loc_22405 _ t ht
    calc _ ≤ 1 * Core.finite_place_absolute_value p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.finite_place_absolute_value p _ ≤ _
    rw [finite_place_absolute_value_mul, finite_place_absolute_value_pow]
    have hq : Core.finite_place_absolute_value p ((Q.map (ev h_loc_41)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact eval_integral_norm_le_one p h_loc_41 h_loc_22405 _ t ht
    calc _ ≤ Core.finite_place_absolute_value p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def definable_exists (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem extended_embedding_apply (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    definable_exists z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [definable_exists]

theorem digit_exponent_injective (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (definable_exists z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [extended_embedding_apply, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem digit_exponent_le (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : definable_exists z D1 ι k ≤ D1 := by
  rw [extended_embedding_apply]; split_ifs <;> omega

theorem monomial_total_degree_le (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (definable_exists z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => digit_exponent_le z D1 ι k
    _ = 10 * D1 := by simp

theorem vars_digit_monomial_subset (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (definable_exists z D1 ι) (1 : ℤ)).vars ⊆ digit_indices z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, extended_embedding_apply] at hk
  simp only [digit_indices, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem monomial_complexity_le_one_1 (e : Fin 10 →₀ ℕ) : coefficient_complexity (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [coefficient_complexity, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem coeff_digit_sum (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (h_loc_25129 : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ)).coeff (definable_exists z D1 h_loc_25129) = v h_loc_25129 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single h_loc_25129 (fun b _ hb => by rw [if_neg ((digit_exponent_injective z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem vars_digit_sum_subset (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ)).vars ⊆ digit_indices z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (vars_digit_monomial_subset z D1 ι))

theorem linear_combination_total_degree_le (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (monomial_total_degree_le z D1 ι))

theorem complexity_digit_sum_le (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (wed_100 : ∀ ι, (v ι).natAbs ≤ B) :
    coefficient_complexity (∑ ι, v ι • monomial (definable_exists z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((polynomial_degree_result _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (polynomial_norm_mul_le _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (coefficient_complexity_const_le _) (monomial_complexity_le_one_1 _)
          _ ≤ B := by rw [mul_one]; exact wed_100 ι
    _ = D1 ^ z * B := by simp

theorem vars_coordinate_substitution_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (triangular_coordinate_shear j c i).vars ⊆ {i, j} := by
  classical
  unfold triangular_coordinate_shear
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end residue_matrix_condition_6.X.DedekindPolynomial

import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

namespace polynomial_abs_value_property

lemma non_102 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have wed_100 : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact wed_100.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma valuation_cover_pos (m : ℤ) : 0 < inv_product_pos_and_le_inv_mul_pow m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma exists_root_family_of_splits {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, is_root_family f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have exists_weighted_homogeneous_monic_relation : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← exists_weighted_homogeneous_monic_relation, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold is_root_family
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma exists_power_relation_over_adjoin {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : is_root_family f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨eva_108, exi_115⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact eva_108 (Polynomial.map_zero _)
  have is_unit_of_matrix_base_change : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, is_unit_of_matrix_base_change, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at exi_115
  rcases mul_eq_zero.mp exi_115 with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (factorial_smul_divided_power : absolute_value_bound_condition_1) (h_loc_8650 : number_field_absolute_value_condition_12)
    (ε constantZero_1 : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (height_ratio_le : ∀ (jet_eval : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      jet_eval.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        vector_height α / finrank ℚ E ≤
          (1 + ε) * (finite_place_set_weight {w | ¬ iterated_derivative_bound jet_eval w} + Real.log |(NumberField.discr ℚ : ℝ)|) + constantZero_1)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), is_root_family f α →
      w (q : E) ≤ eq_pairing_of_step_bounds w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (map_zeta_ratio_inv_action determinant_product_equations_of_fintype : ℂ) (coordinate_height_bound_one : map_zeta_ratio_inv_action ∈ f.rootSet ℂ)
    (hz2 : determinant_product_equations_of_fintype ∈ f.rootSet ℂ) :
    ‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ ≤ Real.exp constantZero_1 * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have h_loc_1568 := valuation_cover_pos (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (map_zeta_ratio_inv_action - determinant_product_equations_of_fintype)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos h_loc_1568 _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp coordinate_height_bound_one).1 (Polynomial.map_zero _)
  have h_ne_zero_861 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr eq_zero_of_rat_mul_integral
  have h_loc_11651 : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := exists_root_family_of_splits f hs
  have h_inj_153 : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have h_inj_180 : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, h_loc_19178⟩ := factorial_smul_divided_power ℤ E f f.natDegree α eq_zero_of_rat_mul_integral hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with h_loc_20177
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ h_inj_153] at h_loc_19178
    exact hD h_loc_19178
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra eva_108
    apply hP
    rcases lt_or_gt_of_ne eva_108 with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set jet_eval : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with h_arg_2857
  have h_mem_1557 : jet_eval.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [h_ne_zero_861]
    rw [h_arg_2857, Polynomial.map_mul, map_C, Polynomial.map_map, h_loc_11651, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : jet_eval.Monic := by
    rw [Monic.def, h_arg_2857, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [h_ne_zero_861]
  have h_loc_10131 : is_root_family jet_eval α := by
    rw [is_root_family, hmonic.leadingCoeff, map_one, C_1, one_mul, h_mem_1557]
  obtain ⟨-, hQP⟩ := factorial_smul_divided_power ℚ E jet_eval f.natDegree α hmonic.ne_zero h_loc_10131
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have h_loc_1624 : jet_eval.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply h_inj_180
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using h_loc_19178.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero h_ne_zero_861 hD
  obtain ⟨hTfin, h_loc_14135⟩ := h_loc_8650.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ iterated_derivative_bound jet_eval w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (non_102 w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := non_102 w f.leadingCoeff
    have hb := non_102 w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have analytic_polynomial_condition_of_special_linear : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, jet_eval, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [h_arg_2857, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using non_102 w (f.coeff i)
    · have h2 := congrArg w h_loc_1624
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have h_loc_9509 : finite_place_set_weight {w : FinitePlace ℚ | ¬ iterated_derivative_bound jet_eval w} ≤
      Real.log (inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr)) := by
    rw [← h_loc_14135]
    exact (h_loc_8650.1 ℚ _ _).2 hTfin hsub
  have h_loc_16352 := height_ratio_le jet_eval α hinj h_mem_1557
  rw [NumberField.discr_rat] at h_loc_16352
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at h_loc_16352
  have h_le_6254 : vector_height α / finrank ℚ E ≤
      (1 + ε) * Real.log (inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr)) + constantZero_1 := by
    have : (1 + ε) * finite_place_set_weight {w : FinitePlace ℚ | ¬ iterated_derivative_bound jet_eval w} ≤
        (1 + ε) * Real.log (inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left h_loc_9509 (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : vector_height α = Real.log (mulHeight x) := rfl
  have h_loc_5752 : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ := by
    intro v
    obtain ⟨i, hi⟩ := exists_power_relation_over_adjoin f α hα v.embedding map_zeta_ratio_inv_action coordinate_height_bound_one
    obtain ⟨j, hj⟩ := exists_power_relation_over_adjoin f α hα v.embedding determinant_product_equations_of_fintype hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := h_loc_5752 v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have h_loc_22238 : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, h_loc_22238, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have h_mem_1209 : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero h_loc_22238), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at h_mem_1209
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have h_loc_20834 : eq_pairing_of_step_bounds w.1 α = w (x p) := hp.symm
    rw [h_loc_20834] at hwq
    have h_le_1791 : 0 < w (q : E) := w.1.pos h_loc_22238
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ h_le_1791, mul_one]
    exact hwq
  have h_loc_1904 : (‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := h_loc_5752 v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have h_loc_3471 : (‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [h_mem_1209]
    refine h_loc_1904.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have log_size_le : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_mem_1226 : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have exh_100 := Real.log_le_log (by positivity) h_loc_3471
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) h_mem_1226.ne', Real.log_pow] at exh_100
  rw [hdiff, div_le_iff₀ hn] at h_le_6254
  set L := Real.log (inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + constantZero_1 with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ log_size_le.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 log_size_le
  rw [Real.rpow_def_of_pos h_loc_1568, Real.rpow_def_of_pos h_mem_1226, ← Real.exp_add, ← Real.exp_add]
  calc ‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖ = Real.exp (Real.log ‖map_zeta_ratio_inv_action - determinant_product_equations_of_fintype‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end polynomial_abs_value_property


theorem polynomial_abs_value_property : integral_extension_abs_value_product_condition := by
  intro factorial_smul_divided_power h_loc_8650 height_ratio_le d ε hε
  obtain ⟨constantZero_1, hB0⟩ := height_ratio_le d 1 ε hε
  refine ⟨Real.exp constantZero_1, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw map_zeta_ratio_inv_action coordinate_height_bound_one determinant_product_equations_of_fintype hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact polynomial_abs_value_property.bound factorial_smul_divided_power h_loc_8650 ε constantZero_1 hε f N q
    (fun jet_eval α => hB0 ℚ E (by simp) jet_eval α) hD hN hq (hw E) hs map_zeta_ratio_inv_action determinant_product_equations_of_fintype coordinate_height_bound_one hz2

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

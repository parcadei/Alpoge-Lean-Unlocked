import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

namespace absolute_value_of_polynomial_evaluation

theorem exists_splitting_generator (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, is_root_family f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have exists_weighted_homogeneous_monic_relation : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, exists_weighted_homogeneous_monic_relation]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold is_root_family
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have h_le_1280 : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h_le_1280
    exact ⟨⟨i, hi⟩, e⟩

theorem eventually_plane_integral_estimate (α β q x derivation_expansion_with_integral_remainder : ℂ) (y : ℝ) (hy : 0 < y) (hyc : derivation_expansion_with_integral_remainder = y) (hx : x = q * derivation_expansion_with_integral_remainder)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * derivation_expansion_with_integral_remainder) * (x - β * derivation_expansion_with_integral_remainder))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have h_loc_7045 : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_loc_7045 (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem compare_local_measure_profiles (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end absolute_value_of_polynomial_evaluation

theorem absolute_value_of_polynomial_evaluation : integral_extension_absolute_value_height_bound := by
  intro hS hT hD d ε hε
  obtain ⟨h_loc_1568, log_height_le_of_size_bound⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := log_height_le_of_size_bound d
  set e : ℝ := ε / (3 * d + 1) with h_arg_13085
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set vector_submodule_of_matrix := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have h_loc_13761 : 0 < K := by positivity
  have h_lt_73 : 0 < vector_submodule_of_matrix := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * vector_submodule_of_matrix * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos h_lt_73) (Real.rpow_pos_of_pos h_loc_13761 e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq h_loc_18864
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, h_arg_291, scaled_root_bound, -, h_arg_836⟩ := hc f hfne rfl
  have h_mem_1761 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_mem_1761 α hα
  have hqb := h_mem_1761 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_arg_1444
  set y : ℤ := (q.den : ℤ) with h_arg_2900
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_arg_2900]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_arg_1444, h_arg_2900, Rat.cast_def]
    push_cast
    field_simp
  have h_loc_9597 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_arg_2900]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with h_arg_13208
  have h_loc_1771 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_arg_2900, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_arg_1444, h_arg_2900, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← h_arg_13208] at h1
    simpa [h_arg_2900] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← h_loc_1771, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, h_loc_19048, hmem⟩ := absolute_value_of_polynomial_evaluation.exists_splitting_generator f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', h_le_1675, h_loc_24276, h_le_3010, h_arg_2025, h_arg_1681⟩ :=
    hT f f.natDegree x y V αs rfl h_loc_19048 hcop h_arg_13208 hV0
  have hei_109 := absolute_value_of_polynomial_evaluation.eventually_plane_integral_estimate α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 h_loc_9597 hxC h_loc_18864 hqa hqb
  have hdiff := h_arg_1681 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at hei_109
  have height_linear_forms_le := (hB g h_le_1675 (by rw [h_le_3010]; exact hdisc) (β' a) (h_arg_2025 a) (β' b) (h_arg_2025 b)).1
  have h_loc_16078 : integer_polynomial_height_1 g = integer_polynomial_height_1 f := by simp only [integer_polynomial_height_1, h_le_3010, h_le_1675]
  rw [h_loc_16078, h_loc_24276, h_le_3010] at height_linear_forms_le
  have h_ne_zero_378 : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, rea_104, -⟩ := h_loc_1568 (V * f.discr)
  have h_loc_8701 := rea_104 h_ne_zero_378
  have module_condition_of_extension : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := scaled_root_bound α hα
    have h2 := scaled_root_bound β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, h_loc_9597, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right module_condition_of_extension hy0.le]
  have h_loc_9741 := h_arg_836 x y
  rw [← h_arg_13208, hyR] at h_loc_9741
  have h_loc_10553 := absolute_value_of_polynomial_evaluation.compare_local_measure_profiles c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR h_loc_9741 h_arg_291
  have h_le_1297 : inv_product_pos_and_le_inv_mul_pow (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc inv_product_pos_and_le_inv_mul_pow (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_loc_8701
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_loc_10553
  set T := size f * (q.den : ℝ) with h_arg_14208
  have pol_110 : 1 ≤ T := by nlinarith
  have ten_101 : inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) h_le_1297 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow h_loc_13761.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [h_arg_13085]
          push_cast
          field_simp
  have h_lt_70 : 0 < integer_polynomial_height_1 f := by
    unfold integer_polynomial_height_1
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (h_loc_1568 f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have polynomial_height_condition_holds_8 : 0 < K ^ e := Real.rpow_pos_of_pos h_loc_13761 e
  have h_loc_17865 : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ vector_submodule_of_matrix * integer_polynomial_height_1 f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e := height_linear_forms_le
      _ ≤ vector_submodule_of_matrix * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_lt_70.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ vector_submodule_of_matrix * integer_polynomial_height_1 f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left ten_101 (mul_pos h_lt_73 h_lt_70).le
  have h2 := hei_109.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos h_lt_73) polynomial_height_condition_holds_8)
    (mul_pos (mul_pos h_lt_70 (pow_pos hy0 2)) h_loc_17865))]
  convert h2 using 1
  ring


end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

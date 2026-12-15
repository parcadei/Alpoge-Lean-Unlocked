import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma expansion_coeff_eq_1 (P : Place_1 k F) (z f : F) (i : ℤ) :
    (P.exists_dual_tangent_expansion z f).coeff i = P.exists_nonzero_coeff_expansion z i f := by
  have hsupp : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [Place_1.exists_nonzero_coeff_expansion, lt_of_not_ge hlt])
  simp only [Place_1.exists_dual_tangent_expansion, hsupp, ↓reduceDIte]

private lemma neighborhood_condition_prod (hC : place_order_of_nonzero_constant_eq_zero) [IsCurveFunctionField k F] (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuation_exponent_inv_3 (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) [IsCurveFunctionField k F] (P : Place_1 k F) {a : F}
    (ha : a ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, neighborhood_condition_prod hC] at h
  omega

private lemma valuation_neg (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) [IsCurveFunctionField k F] (P : Place_1 k F) {a : F}
    (ha : a ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (-a) = P.valuation_pow_degree_le_of_total_degree_le a := by
  have h1 : P.valuation_pow_degree_le_of_total_degree_le (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma transfer_of_surjective_reindexing (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) [IsCurveFunctionField k F] (P : Place_1 k F)
    {a : F} {c : k} (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have wed_100 : P.val a = Classical.choose hex := by simp only [Place_1.val, hex, ↓reduceDIte]
  rw [wed_100]
  set c' := Classical.choose hex
  have hneg : P.finrank_le_sum_local_contributions 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [valuation_neg hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra eva_108
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm eva_108)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma order_mul_uniformizer_pow (hP : polynomial_extension_condition_13) [IsCurveFunctionField k F] (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := by
  have hex := hP k F P
  simp only [Place_1.exists_bounded_homogeneous_reduction, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma expansion_constant_mul (hE : field_polynomial_condition_3) [IsCurveFunctionField k F] (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g ∧
      P.exists_nonzero_coeff_expansion z i (algebraMap k F c * f) = c * P.exists_nonzero_coeff_expansion z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← expansion_coeff_eq_1, ← expansion_coeff_eq_1, ← expansion_coeff_eq_1, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← expansion_coeff_eq_1, ← expansion_coeff_eq_1, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma local_coeff_zero (hE : field_polynomial_condition_3) [IsCurveFunctionField k F] (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (i : ℤ) : P.exists_nonzero_coeff_expansion z i 0 = 0 := by
  have h := (expansion_constant_mul hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma ne_zero_of_place_value_ne_zero (hE : field_polynomial_condition_3) [IsCurveFunctionField k F] (P : Place_1 k F) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem finite_field_family_valuation_condition : valuation_dimension_condition_1 := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := order_mul_uniformizer_pow hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.exists_residue_specialization, add_div]
      exact (expansion_constant_mul hE P hz _ _ _ 0).1
    · simp only [Frame.exists_residue_specialization, mul_div_assoc]
      exact (expansion_constant_mul hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := order_mul_uniformizer_pow hP P
    simp only [Frame.exists_residue_specialization]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.exists_bounded_homogeneous_reduction = 0
    · rw [hg]; exact local_coeff_zero hE P hz _
    · have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.exists_bounded_homogeneous_reduction ≠ 0 := fun h => hg (by rw [h, div_zero])
      have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le (f / Φ.D P.exists_bounded_homogeneous_reduction) = P.valuation_pow_degree_le_of_total_degree_le f - P.valuation_pow_degree_le_of_total_degree_le (Φ.D P.exists_bounded_homogeneous_reduction) := by
        rw [div_eq_mul_inv, hM k F P _ _ eq_zero_of_rat_mul_integral (inv_ne_zero hD0), valuation_exponent_inv_3 hM hC P hD0]; ring
      have hle : P.valuation_pow_degree_le_of_total_degree_le (Φ.D P.exists_bounded_homogeneous_reduction) ≤ P.valuation_pow_degree_le_of_total_degree_le f := hf.resolve_left eq_zero_of_rat_mul_integral
      simp only [Place_1.exists_nonzero_coeff_expansion]
      simp [show (-1 : ℤ) < P.valuation_pow_degree_le_of_total_degree_le (f / Φ.D P.exists_bounded_homogeneous_reduction) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have h_loc_8439 := order_mul_uniformizer_pow hP P
    have h_loc_6599 := ne_zero_of_place_value_ne_zero hE P hz
    have hres : Φ.exists_residue_specialization P f = P.exists_nonzero_coeff_expansion z (-1) (f / Φ.D z) := hR k F Φ P _ _ f h_loc_8439 hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with h_arg_11927
    by_cases hg : g = 0
    · rw [hg, local_coeff_zero hE P hz, zero_mul]
      exact (transfer_of_surjective_reindexing hM hA hC P (c := 0) (by left; simp)).symm
    · have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hg (by rw [h_arg_11927, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [h_arg_11927, h, div_zero])
      have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le g = P.valuation_pow_degree_le_of_total_degree_le f - P.valuation_pow_degree_le_of_total_degree_le (Φ.D z) := by
        rw [h_arg_11927, div_eq_mul_inv, hM k F P _ _ eq_zero_of_rat_mul_integral (inv_ne_zero hD0), valuation_exponent_inv_3 hM hC P hD0]; ring
      have hle : P.valuation_pow_degree_le_of_total_degree_le (Φ.D z) - 1 ≤ P.valuation_pow_degree_le_of_total_degree_le f := hf.resolve_left eq_zero_of_rat_mul_integral
      have h_ne_zero_105 : P.finrank_le_sum_local_contributions 0 (g * z) := by
        right; rw [hM k F P _ _ hg h_loc_6599, hz]; omega
      set c := P.val (g * z) with h_arg_12545
      have h1 := hV k F P _ h_ne_zero_105
      rw [← h_arg_12545] at h1
      have h_loc_874 : P.finrank_le_sum_local_contributions 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero h_loc_6599), valuation_exponent_inv_3 hM hC P h_loc_6599, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz h_loc_874 (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end w_arith.IntermediateFieldIndependence_2

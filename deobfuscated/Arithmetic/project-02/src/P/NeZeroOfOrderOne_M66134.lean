import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem ne_zero_of_order_one_1 (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.valuation_eq_exp_neg_order] at hz
  exact absurd hz (by norm_num)

private theorem expansion_coeff_uniformizer_zpow (hU : polynomial_condition_over_intermediate_field) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (n i : ℤ) : P.exists_nonzero_coeff_expansion z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.local_contribution_bound_zero 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem local_coeff_zero (hU : polynomial_condition_over_intermediate_field) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (i : ℤ) : P.exists_nonzero_coeff_expansion z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.local_contribution_bound_zero 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem laurent_coeff_eventually_zero (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition) (P : Place_1 k F)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.exists_nonzero_coeff_expansion z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ local_coeff_zero hU P hz i⟩
  · exact ⟨P.valuation_pow_degree_le_of_total_degree_le f, (hO k F P z f hz hf).1⟩

private theorem expansion_eq_coeff (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition) (P : Place_1 k F) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f) (f : F)
    (i : ℤ) : P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := laurent_coeff_eventually_zero hU hO P hz f
  have h_loc_15932 : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, Place_1.exists_dual_tangent_expansion, dite_eq_left h_loc_15932]

private theorem expansion_coeff_add (hH : field_polynomial_condition_3) (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition) (P : Place_1 k F)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ) (a b : F) :
    P.exists_nonzero_coeff_expansion z i (a + b) = P.exists_nonzero_coeff_expansion z i a + P.exists_nonzero_coeff_expansion z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [expansion_eq_coeff hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem expansion_sub (hH : field_polynomial_condition_3) (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition) (P : Place_1 k F)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ) (a b : F) :
    P.exists_nonzero_coeff_expansion z i (a - b) = P.exists_nonzero_coeff_expansion z i a - P.exists_nonzero_coeff_expansion z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [expansion_eq_coeff hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem expansion_coeff_const_mul (hH : field_polynomial_condition_3) (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition)
    (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ) (c : k) (a : F) :
    P.exists_nonzero_coeff_expansion z i (algebraMap k F c * a) = c * P.exists_nonzero_coeff_expansion z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [expansion_eq_coeff hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem laurent_coeff_sum (hH : field_polynomial_condition_3) (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition)
    (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.exists_nonzero_coeff_expansion z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.exists_nonzero_coeff_expansion z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [local_coeff_zero hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, expansion_coeff_add hH hU hO P hz,
      expansion_coeff_const_mul hH hU hO P hz, ih]

private theorem residue_zero_of_regular (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition) (P : Place_1 k F)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {g : F} (hg : P.finrank_le_sum_local_contributions 0 g) : P.exists_nonzero_coeff_expansion z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact local_coeff_zero hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.filtration_iff_le_valuation hg0).mp hg; omega)

private theorem derivation_mem_local_ring (hD : extension_polynomial_criterion) (P : Place_1 k F) {z' : F} (hz' : P.valuation_pow_degree_le_of_total_degree_le z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem residue_derivation_eq_zero (hU : polynomial_condition_over_intermediate_field) (hD : extension_polynomial_criterion) (P : Place_1 k F)
    {z' : F} (hz' : P.valuation_pow_degree_le_of_total_degree_le z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.exists_nonzero_coeff_expansion z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', expansion_coeff_uniformizer_zpow hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem residue_pow_mul_deriv_eq_zero (hU : polynomial_condition_over_intermediate_field) (hD : extension_polynomial_criterion) (P : Place_1 k F)
    {z' : F} (hz' : P.valuation_pow_degree_le_of_total_degree_le z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.exists_nonzero_coeff_expansion z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : IsCurveFunctionField k F).field_identity_eq
  have eva_108 : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h_loc_12323 : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr eva_108
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_loc_12323, one_mul]
  rw [key]
  exact residue_derivation_eq_zero hU hD P hz' hD' _

private theorem residue_log_deriv_unit (hH : field_polynomial_condition_3) (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition)
    (hD : extension_polynomial_criterion) (hM : intermediate_field_polynomial_condition_52) (h_loc_3178 : intermediate_field_polynomial_principle) (P : Place_1 k F) {z' u : F}
    (hz' : P.valuation_pow_degree_le_of_total_degree_le z' = 1) (hu0 : u ≠ 0) (hu : P.valuation_pow_degree_le_of_total_degree_le u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.exists_nonzero_coeff_expansion z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz'
  have h_mem_55 : u ∈ P.R := (h_loc_3178 k F P u).mpr (Or.inr hu.ge)
  have hdu : P.finrank_le_sum_local_contributions 0 (D' u) := (h_loc_3178 k F P _).mp (derivation_mem_local_ring hD P hz' hD' h_mem_55)
  have hiu : P.finrank_le_sum_local_contributions 0 u⁻¹ := Or.inr (by rw [P.valuation_exponent_inv_3 hM hu0, hu]; norm_num)
  have hreg : P.finrank_le_sum_local_contributions 0 (D' u * u⁻¹) := by
    have := P.place_bound_const_mul hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, expansion_coeff_add hH hU hO P hz', expansion_coeff_uniformizer_zpow hU P hz', ite_eq_left rfl,
    residue_zero_of_regular hU hO P hz' hreg, add_zero]

private theorem residue_change_of_parameter (hH : field_polynomial_condition_3) (hU : polynomial_condition_over_intermediate_field) (hO : interpolation_intermediate_polynomial_condition)
    (hD : extension_polynomial_criterion) (hM : intermediate_field_polynomial_condition_52) (h_loc_3178 : intermediate_field_polynomial_principle) (P : Place_1 k F) {z z' : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (hz' : P.valuation_pow_degree_le_of_total_degree_le z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.exists_nonzero_coeff_expansion z (-1) g = P.exists_nonzero_coeff_expansion z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := laurent_coeff_eventually_zero hU hO P hz g
  obtain ⟨m', h_le_2904, h_arg_4657⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.exists_nonzero_coeff_expansion z i g) * z ^ i :=
    ⟨_, rfl⟩
  have aev_102 : ∀ i, P.exists_nonzero_coeff_expansion z i s = if i ∈ Finset.Ico m' 0 then P.exists_nonzero_coeff_expansion z i g else 0 := by
    intro i
    rw [hs, laurent_coeff_sum hH hU hO P hz]
    simp only [expansion_coeff_uniformizer_zpow hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.finrank_le_sum_local_contributions 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [expansion_sub hH hU hO P hz, aev_102]
    by_cases hle : m' ≤ P.valuation_pow_degree_le_of_total_degree_le (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have h_mem_1236 : z ∈ P.R := (h_loc_3178 k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.finrank_le_sum_local_contributions 0 (D' z) := (h_loc_3178 k F P _).mp (derivation_mem_local_ring hD P hz' hD' h_mem_1236)
  have hreg : P.finrank_le_sum_local_contributions 0 ((g - s) * D' z) := by
    have := P.place_bound_const_mul hM hh hDz
    rwa [zero_add] at this
  have h_loc_5629 : ∀ i, P.exists_nonzero_coeff_expansion z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have h_loc_8973 := ne_zero_of_order_one_1 P hz'
      have h_loc_8439 := ne_zero_of_order_one_1 P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero h_loc_8439 h_loc_8973
      have hu : P.valuation_pow_degree_le_of_total_degree_le (z / z') = 0 := by rw [P.ord_div hM h_loc_8439 h_loc_8973, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := residue_log_deriv_unit hH hU hO hD hM h_loc_3178 P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact residue_pow_mul_deriv_eq_zero hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.exists_nonzero_coeff_expansion z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.exists_nonzero_coeff_expansion z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, expansion_coeff_add hH hU hO P hz', laurent_coeff_sum hH hU hO P hz',
    residue_zero_of_regular hU hO P hz' hreg, add_zero]
  simp only [h_loc_5629, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨h_arg_4657, by norm_num⟩)]

theorem finite_integer_valuation_bound : valuation_extension_property_26 := by
  intro hH hU hO hD derivation_mem_2 hFE hM _ hC h_loc_3178 _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuation_eq_exp_neg_order] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := derivation_mem_2 k F D' Φ.D z' hD'
  have h_loc_8439 : Φ.D z ≠ 0 := Φ.deriv_ne_zero_of_order_one_1 hC hFE derivation_mem_2 P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply h_loc_8439
    rw [hmul, h, mul_zero]
  rw [residue_change_of_parameter hH hU hO hD hM h_loc_3178 P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end w_arith.IntermediateFieldIndependence_2

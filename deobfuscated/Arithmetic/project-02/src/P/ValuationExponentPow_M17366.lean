import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace IntNatCast

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem coeff_eq_zero_below_valuation (P : Place_1 k F) (z f : F) {i : ℤ} (h : i < P.valuation_pow_degree_le_of_total_degree_le f) :
    P.exists_nonzero_coeff_expansion z i f = 0 := by
  unfold Place_1.exists_nonzero_coeff_expansion
  simp [h]

private theorem expansion_coeff_eq_1 (P : Place_1 k F) (z f : F) (i : ℤ) :
    (P.exists_dual_tangent_expansion z f).coeff i = P.exists_nonzero_coeff_expansion z i f := by
  have hs : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (coeff_eq_zero_below_valuation P z f (lt_of_not_ge hlt))
  unfold Place_1.exists_dual_tangent_expansion
  simp only [hs, ↓reduceDIte]

variable [IsCurveFunctionField k F]

private theorem neighborhood_condition_prod (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem valuation_exponent_inv_3 (hC : place_order_of_nonzero_constant_eq_zero) (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {a : F} (ha : a ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, neighborhood_condition_prod hC] at h
  omega

private theorem valuation_exponent_pow (hC : place_order_of_nonzero_constant_eq_zero) (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.valuation_pow_degree_le_of_total_degree_le (a ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le a
  | 0 => by simp [neighborhood_condition_prod hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, valuation_exponent_pow hC hM P ha n]
    push_cast
    ring

private theorem valuation_exponent_zpow_1 (hC : place_order_of_nonzero_constant_eq_zero) (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.valuation_pow_degree_le_of_total_degree_le (a ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, valuation_exponent_pow hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, valuation_exponent_inv_3 hC hM P (pow_ne_zero _ ha), valuation_exponent_pow hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem derivation_uniformizer_ne_zero (hH : field_polynomial_condition_3) (h_loc_17076 : extension_polynomial_criterion) (Φ : Frame k F)
    (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have h_loc_16179 : ∀ (i : ℤ) (f : F), P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := fun i f => by
    rw [hφ, expansion_coeff_eq_1]
  have h1 := (h_loc_17076 k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [h_loc_16179] at h1

end IntNatCast

open IntNatCast in
theorem valuation_intermediate_field : valuation_descent_condition_31 := by
  intro hH _ h_loc_17076 _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.exists_residue_specialization
  have hz : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := by
    have h := hP k F P
    unfold Place_1.exists_bounded_homogeneous_reduction
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.exists_bounded_homogeneous_reduction
  have h_loc_8439 : z ≠ 0 := fun h => by
    rw [h, P.valuation_eq_exp_neg_order] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := derivation_uniformizer_ne_zero hH h_loc_17076 Φ P hz
  obtain ⟨φ, hφ, h_loc_21117⟩ := hH k F P z hz
  set m := P.valuation_pow_degree_le_of_total_degree_le g
  have h_le_1494 : z ^ m ≠ 0 := zpow_ne_zero m h_loc_8439
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero h_le_1494)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ h_le_1494, mul_one]
  have polynomial_bound_of_arithmetic_point : P.valuation_pow_degree_le_of_total_degree_le u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero h_le_1494), valuation_exponent_inv_3 hC hM P h_le_1494, valuation_exponent_zpow_1 hC hM P h_loc_8439, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with h_loc_21456
  have hY : -1 < P.valuation_pow_degree_le_of_total_degree_le Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have h_mem_1236 : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have h_mem_55 : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [polynomial_bound_of_arithmetic_point]))
    have hdu : D' u ∈ P.R :=
      (h_loc_17076 k F P z D' 0 hz (fun c => by simp [hD'])).1.2 h_mem_1236 u h_mem_55
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [h_loc_21456, h0, zero_div, P.valuation_eq_exp_neg_order]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [h_loc_21456, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), valuation_exponent_inv_3 hC hM P hu0, polynomial_bound_of_arithmetic_point]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [h_loc_21456]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ h_loc_8439]
    field_simp
    ring
  have h_loc_16179 : ∀ (i : ℤ) (f : F), P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := fun i f => by
    rw [hφ, expansion_coeff_eq_1]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [h_loc_16179, hX, map_add, map_mul, map_inv₀, h_loc_21117, hinv, map_intCast, HahnSeries.coeff_add,
    ← h_loc_16179, coeff_eq_zero_below_valuation P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end w_arith.IntermediateFieldIndependence_2

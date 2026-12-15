module
public import P.ExplicitInequalities_M28577
public import P.IntegralValuationConditionHolds_M36050

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open w_arith.V

section Place_1
variable {K : Type} [Field K] [CharZero K]

theorem derivation_valuation_bound_of_unit_fractions (v : Valuation K (WithZero (Multiplicative ℤ)))
    (B : Subalgebra ℚ K) (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a)
    (d : Derivation ℚ K K) {q : K} (tan_101 : q ≠ 0) (hq : v q < 1) (hdi_100 : v (d q / q) ≤ 1) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (max (v (d a)) (v (d b))) 1 := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr tan_101)
  have h_lt_1211 : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) < ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have h_loc_5649 : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ tan_101
  have hlo_102 : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) =
      ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) + ((Multiplicative.toAdd α : ℤ) : K) * (d q / q) := by
    rw [FieldExtensionData.log_deriv_mul_of_ne_zero d hxe h_loc_5649, FieldExtensionData.log_deriv_zpow_1 d hx,
      FieldExtensionData.log_deriv_zpow_1 d tan_101]
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear, mul_one]
  have hab' : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = d a / a - d b / b := by
    rw [hquot, FieldExtensionData.log_deriv_mul_of_ne_zero d ha0 (inv_ne_zero analytic_polynomial_condition_of_special_linear), FieldExtensionData.log_derivative_inv_1 d analytic_polynomial_condition_of_special_linear,
      sub_eq_add_neg]
  have coefficient_linear_map_3 : ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) =
      (d a / a - d b / b) + -(((Multiplicative.toAdd α : ℤ) : K) * (d q / q)) := by
    linear_combination hab' - hlo_102
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := FieldExtensionData.valuation_rat_eq_one_2 v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  have h_loc_3241 : v ((Multiplicative.toAdd α : ℤ) : K) ≤ 1 := by
    have h := hB _ (B.algebraMap_mem ((Multiplicative.toAdd α : ℤ) : ℚ))
    rwa [eq_ratCast, Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v ((d a / a - d b / b) + -(((Multiplicative.toAdd α : ℤ) : K) * (d q / q))) := by rw [coefficient_linear_map_3]
    _ ≤ max (v (d a / a - d b / b)) (v (-(((Multiplicative.toAdd α : ℤ) : K) * (d q / q)))) :=
        Valuation.map_add v _ _
    _ ≤ max (max (v (d a)) (v (d b))) 1 := by
        refine max_le_max ((Valuation.map_sub v _ _).trans_eq ?_) ?_
        · rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
        · rw [Valuation.map_neg, map_mul]
          exact (mul_le_mul' h_loc_3241 hdi_100).trans_eq (one_mul 1)

theorem derivation_of_integral_generators (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (h_loc_13832 : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (tan_101 : q ≠ 0) (hq : v q < 1) (hdi_100 : v (d q / q) ≤ 1)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, projection_intertwines_matrix.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧ v (f.coeff m : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec stable_subspace_of_commuting_span
  obtain ⟨f, pairing_neg_left, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero pairing_neg_left, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have exists_weighted_homogeneous_monic_relation : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) = (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, FieldExtensionData.valuation_rat_eq_one_2 v B hB _ (by positivity), one_mul]
    have h_loc_1687 : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (FieldExtensionData.aeval_mem_larger_subfield R B h_loc_13832 hu _))
        (not_lt.mp fun h => stable_subspace_of_commuting_span k (Nat.lt_succ_self k) ⟨_, exists_weighted_homogeneous_monic_relation, hlead, h⟩)
    have hsub := FieldExtensionData.derivation_eval_error_bound v R d hR (le_of_eq hvu) f
    have height_bound_prod : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, h_loc_1687, one_mul]
    have hlt : v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) := hsub.trans_lt (by rw [height_bound_prod]; exact hdu)
    have h_lt_573 : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = max (v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u))
              (v (Polynomial.aeval u (Polynomial.derivative f) * d u)) :=
            Valuation.map_add_of_distinct_val v (ne_of_lt hlt)
        _ = v (d u) := by rw [max_eq_right (le_of_lt hlt), height_bound_prod]
    have h_ne_zero_629 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have h_loc_8439 : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h_lt_573
      exact h_ne_zero_629 h_lt_573.symm
    have h_lt_222 : 0 < v (Polynomial.aeval u f) := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr h_loc_8439))
    have hgt : v (d u) < v (d (Polynomial.aeval u f) / Polynomial.aeval u f) := by
      rw [map_div₀, h_lt_573, lt_div_iff₀ h_lt_222]
      exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ :=
      derivation_valuation_bound_of_unit_fractions v B hB hunit d tan_101 hq hdi_100 h_loc_8439
    rcases lt_max_iff.mp (hgt.trans_le hle) with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨a, ha, hva, h⟩
      · exact ⟨b, hb, hvb, h⟩
    · exact absurd (hdu.trans h) (lt_irrefl 1)

end Place_1

theorem log_derivative_valuation_le_one : log_deriv_valuation_le_one_of_test_element := by
  intro K _ _ v R B h_loc_13832 hB hint hunit d hR hN q tan_101 hq hdi_100 x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := derivation_valuation_bound_of_unit_fractions v B hB hunit d tan_101 hq hdi_100 hx
  obtain ⟨u0, hu0, h_ne_zero_545, h_ne_zero_629⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨a, ha, hva, h⟩
      · exact ⟨b, hb, hvb, h⟩
    · exact absurd h (lt_irrefl 1)
  have h_le_7551 : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, h_ne_zero_545, ?_⟩
      have h := FieldExtensionData.discrete_value_succ_le (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', h_loc_10463, hlt⟩ :=
        derivation_of_integral_generators v R B h_loc_13832 hB hint hunit d hR tan_101 hq hdi_100 hu hvu h1
      refine ⟨u', hu', h_loc_10463, ?_⟩
      rw [Nat.cast_succ]
      exact FieldExtensionData.discrete_value_succ_le (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have lie_103 : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := h_le_7551 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp lie_103
  obtain ⟨u, hu, -, hle⟩ := h_le_7551 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end w_arith.log_derivative_unit_det_criterion

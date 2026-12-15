module
public import P.FiniteTypeFieldCondition_M09392

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial
open w_arith.V.FieldExtensionData

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem valuation_int_cast_eq_one_of_prime_not_dvd (v : Valuation K (WithZero (Multiplicative ℤ)))
    (B : Subalgebra ℚ K) (hB : ∀ b ∈ B, v b ≤ 1) {m : ℤ} (hm : m ≠ 0) : v (m : K) = 1 := by
  have h := valuation_rat_eq_one_2 v B hB (m : ℚ) (by exact_mod_cast hm)
  rwa [Rat.cast_intCast] at h

private theorem exists_local_derivation_representation
    (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (tan_101 : q ≠ 0) (hq : v q < 1) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ ∃ e m : ℤ, e ≠ 0 ∧ (v x < 1 → m ≠ 0) ∧
      (e : K) * (d x / x) = d a / a - d b / b - (m : K) * (d q / q) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr tan_101)
  have h_lt_1211 : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) <
        ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow,
      ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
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
      ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) +
        ((Multiplicative.toAdd α : ℤ) : K) * (d q / q) := by
    rw [log_deriv_mul_of_ne_zero d hxe h_loc_5649, log_deriv_zpow_1 d hx,
      log_deriv_zpow_1 d tan_101]
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear, mul_one]
  have h_le_4107 : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = d a / a - d b / b := by
    rw [hquot, log_deriv_mul_of_ne_zero d ha0 (inv_ne_zero analytic_polynomial_condition_of_special_linear), log_derivative_inv_1 d analytic_polynomial_condition_of_special_linear,
      sub_eq_add_neg]
  refine ⟨a, ha, b, hb, hva, hvb, -Multiplicative.toAdd β, Multiplicative.toAdd α, by omega,
    fun hlt => ?_, ?_⟩
  · have h : (α : WithZero (Multiplicative ℤ)) <
        ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hα]
      exact hlt
    have h' : Multiplicative.toAdd α < 0 := WithZero.coe_lt_coe.mp h
    omega
  · linear_combination h_le_4107 - hlo_102

private theorem derivation_bound_of_integrality
    (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (h_loc_13832 : R ≤ B)
    (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ z : K, z ≠ 0 ∧ v (d u) < v (d z / z) := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, projection_intertwines_matrix.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧
      v (f.coeff m : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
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
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) =
          (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, valuation_rat_eq_one_2 v B hB _ (by positivity), one_mul]
    have h_loc_1687 : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (aeval_mem_larger_subfield R B h_loc_13832 hu _))
        (not_lt.mp fun h => stable_subspace_of_commuting_span k (Nat.lt_succ_self k) ⟨_, exists_weighted_homogeneous_monic_relation, hlead, h⟩)
    have hsub := derivation_eval_error_bound v R d hR (le_of_eq hvu) f
    have height_bound_prod : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, h_loc_1687, one_mul]
    have hlt : v (d (Polynomial.aeval u f) -
        Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) :=
      hsub.trans_lt (by rw [height_bound_prod]; exact hdu)
    have h_lt_573 : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = v (Polynomial.aeval u (Polynomial.derivative f) * d u) :=
          Valuation.map_add_eq_of_lt_right v hlt
        _ = v (d u) := height_bound_prod
    have h_ne_zero_629 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have h_loc_8439 : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h_lt_573
      exact h_ne_zero_629 h_lt_573.symm
    have h_lt_222 : 0 < v (Polynomial.aeval u f) :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr h_loc_8439))
    refine ⟨_, h_loc_8439, ?_⟩
    rw [map_div₀, h_lt_573, lt_div_iff₀ h_lt_222]
    exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu

private theorem false_of_bounded_strict_growth {P : WithZero (Multiplicative ℤ) → Prop}
    {N : WithZero (Multiplicative ℤ)} (hN : ∀ y, P y → y ≤ N)
    (exists_square_parameter_configuration : ∀ y, P y → 1 < y → ∃ y', P y' ∧ y < y') {y₀ : WithZero (Multiplicative ℤ)}
    (hy₀ : P y₀) (h1 : 1 < y₀) : False := by
  have h_le_7551 : ∀ n : ℕ, ∃ y, P y ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
        y := by
    intro n
    induction n with
    | zero =>
      refine ⟨y₀, hy₀, ?_⟩
      have h := discrete_value_succ_le (j := 0) (y := y₀) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨y, hy, hle⟩ := ih
      have hy1 : (1 : WithZero (Multiplicative ℤ)) < y := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨y', hy', hlt⟩ := exists_square_parameter_configuration y hy hy1
      refine ⟨y', hy', ?_⟩
      rw [Nat.cast_succ]
      exact discrete_value_succ_le (hle.trans_lt hlt)
  have lie_103 : N ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hle⟩ := h_le_7551 0
    have h := hle.trans (hN y hy)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp lie_103
  obtain ⟨y, hy, hle⟩ := h_le_7551 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN y hy))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end Helpers

theorem derivation_bound_of_unit_representation {K : Type} [Field K] [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (h_loc_13832 : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) (hN : ∃ N, ∀ b ∈ B, v (d b) ≤ N) {q : K} (hq : v q < 1)
    (hdi_100 : v (d q) = 1) :
    (∀ b ∈ B, v (q * d b) < 1) ∧ ∀ x : K, x ≠ 0 → v x < 1 → v (q * (d x / x)) = 1 := by
  have tan_101 : q ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hdi_100
    exact zero_ne_one hdi_100
  have h_ne_zero_327 : v q ≠ 0 := (Valuation.ne_zero_iff v).mpr tan_101
  have h_loc_19743 : v q * v (d q / q) = 1 := by rw [map_div₀, hdi_100, mul_one_div_cancel h_ne_zero_327]
  have h_lt_1218 : 1 < v (d q / q) := by
    refine not_le.mp fun h => ?_
    have h' : v q * v (d q / q) ≤ v q * 1 := mul_le_mul' le_rfl h
    rw [h_loc_19743, mul_one] at h'
    exact absurd hq (not_lt.mpr h')
  have hbound : ∀ x : K, x ≠ 0 → ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧
      v (d x / x) ≤ max (v (d q / q)) (max (v (d a)) (v (d b))) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hva, hvb, e, m, he, -, local_valuation_transfer_of_variable_family⟩ :=
      exists_local_derivation_representation v B hunit d tan_101 hq hx
    refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
    have hvm : v (m : K) ≤ 1 := hB _ (by simp)
    calc v (d x / x) = v ((e : K) * (d x / x)) := by
          rw [map_mul, valuation_int_cast_eq_one_of_prime_not_dvd v B hB he, one_mul]
      _ = v ((d a / a - d b / b) - (m : K) * (d q / q)) := by rw [local_valuation_transfer_of_variable_family]
      _ ≤ max (v (d a / a - d b / b)) (v ((m : K) * (d q / q))) := Valuation.map_sub v _ _
      _ ≤ max (max (v (d a)) (v (d b))) (v (d q / q)) := by
          refine max_le_max ?_ ?_
          · refine (Valuation.map_sub v _ _).trans_eq ?_
            rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
          · rw [map_mul]
            exact (mul_le_mul' hvm le_rfl).trans_eq (one_mul _)
      _ = max (v (d q / q)) (max (v (d a)) (v (d b))) := max_comm _ _
  have h_le_4107 : ∀ u ∈ B, v u = 1 → v (d u) < v (d q / q) := by
    intro u hu hvu
    refine not_le.mp fun h_loc_8730 => ?_
    obtain ⟨N, hN⟩ := hN
    refine false_of_bounded_strict_growth
      (P := fun y => ∃ u ∈ B, v u = 1 ∧ v (d q / q) ≤ y ∧ v (d u) = y) (N := N)
      (by rintro y ⟨u, hu, -, -, rfl⟩; exact hN u hu) ?_ ⟨u, hu, hvu, h_loc_8730, rfl⟩
      (h_lt_1218.trans_le h_loc_8730)
    rintro y ⟨u, hu, hvu, h_loc_24416, rfl⟩ h1
    obtain ⟨z, h_loc_8439, hgt⟩ := derivation_bound_of_integrality v R B h_loc_13832 hB hint d hR hu hvu h1
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := hbound z h_loc_8439
    have hle' : v (d z / z) ≤ max (v (d a)) (v (d b)) := by
      rcases le_max_iff.mp hle with h | h
      · exact absurd h (not_le.mpr (h_loc_24416.trans_lt hgt))
      · exact h
    rcases le_max_iff.mp hle' with h | h
    · exact ⟨v (d a), ⟨a, ha, hva, h_loc_24416.trans (hgt.trans_le h).le, rfl⟩, hgt.trans_le h⟩
    · exact ⟨v (d b), ⟨b, hb, hvb, h_loc_24416.trans (hgt.trans_le h).le, rfl⟩, hgt.trans_le h⟩
  have exh_100 : ∀ x : K, x ≠ 0 → v (d x / x) ≤ v (d q / q) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := hbound x hx
    exact hle.trans (max_le le_rfl (max_le (h_le_4107 a ha hva).le (h_le_4107 b hb hvb).le))
  refine ⟨fun b hb => ?_, fun x hx hvx => ?_⟩
  · by_cases analytic_polynomial_condition_of_special_linear : b = 0
    · simp [analytic_polynomial_condition_of_special_linear]
    rcases (hB b hb).lt_or_eq with hlt | heq
    · have h_loc_21280 : v b ≠ 0 := (Valuation.ne_zero_iff v).mpr analytic_polynomial_condition_of_special_linear
      calc v (q * d b) = v q * v (d b / b) * v b := by
            rw [map_mul, map_div₀, mul_assoc, div_mul_cancel₀ _ h_loc_21280]
        _ ≤ v q * v (d q / q) * v b := mul_le_mul' (mul_le_mul' le_rfl (exh_100 b analytic_polynomial_condition_of_special_linear)) le_rfl
        _ = v b := by rw [h_loc_19743, one_mul]
        _ < 1 := hlt
    · calc v (q * d b) = v q * v (d b) := map_mul v _ _
        _ < v q * v (d q / q) := mul_lt_mul_of_pos_left (h_le_4107 b hb heq) (zero_lt_iff.mpr h_ne_zero_327)
        _ = 1 := h_loc_19743
  · obtain ⟨a, ha, b, hb, hva, hvb, e, m, he, hm, local_valuation_transfer_of_variable_family⟩ :=
      exists_local_derivation_representation v B hunit d tan_101 hq hx
    have hvm := valuation_int_cast_eq_one_of_prime_not_dvd v B hB (hm hvx)
    have hA : v (d a / a - d b / b) < v ((m : K) * (d q / q)) := by
      rw [map_mul, hvm, one_mul]
      refine (Valuation.map_sub v _ _).trans_lt ?_
      rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
      exact max_lt (h_le_4107 a ha hva) (h_le_4107 b hb hvb)
    have hdx : v (d x / x) = v (d q / q) := by
      calc v (d x / x) = v ((e : K) * (d x / x)) := by
            rw [map_mul, valuation_int_cast_eq_one_of_prime_not_dvd v B hB he, one_mul]
        _ = v ((d a / a - d b / b) - (m : K) * (d q / q)) := by rw [local_valuation_transfer_of_variable_family]
        _ = v ((m : K) * (d q / q)) := Valuation.map_sub_eq_of_lt_right v hA
        _ = v (d q / q) := by rw [map_mul, hvm, one_mul]
    rw [map_mul, hdx, h_loc_19743]

end Corollaries_1.GeneratedCotangent_1

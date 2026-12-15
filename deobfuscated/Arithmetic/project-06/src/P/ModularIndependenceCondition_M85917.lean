module
public import P.LevelBoundOfFreeFamily_M73768

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace ideal_growth_bound

theorem exists_independent_configuration {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx1 : x ≤ 1) (hy1 : y < 1) {α β l m : ℕ} (hlm : l < m) (h : x ^ α * y ^ l = x ^ β * y ^ m) :
    ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ y ^ e = x ^ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlm
  have h' : x ^ α = x ^ β * y ^ (d + 1) := by
    apply mul_right_cancel₀ (pow_ne_zero l hy)
    rw [h, mul_assoc, ← pow_add]
    congr 2
    omega
  have h_loc_14963 : y ^ (d + 1) < 1 := by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hy1.le d)) hy1
  rcases le_or_gt α β with hab | hab
  · exfalso
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : x ^ α * 1 = x ^ α * (x ^ r * y ^ (d + 1)) :=
      calc x ^ α * 1 = x ^ α := mul_one _
        _ = x ^ (α + r) * y ^ (d + 1) := h'
        _ = x ^ α * (x ^ r * y ^ (d + 1)) := by rw [pow_add, mul_assoc]
    have h2 := mul_left_cancel₀ (pow_ne_zero α hx) h1
    exact lt_irrefl (1 : Γ) (h2.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hx1 r)) h_loc_14963))
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨d + 1, r + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero β hx)
    rw [← h', ← pow_add, add_assoc]

end ideal_growth_bound

theorem modular_independence_condition_1 : ideal_growth_bound := by
  intro K _ _ O n h z i a hz hO ha ha0
  classical
  obtain ⟨p, hpa, hpb, hpX⟩ := plane_point_data.level_bound_of_free_family i hz ha
  set c : ℕ → K := fun l => aeval z (p.coeff l) with hc
  set D := p.natDegree
  have h_mem_1253 : ∀ j, z j ∈ O := hO.1.2
  have hzi : O.valuation (z i) ≠ 0 := O.valuation.ne_zero_iff.2 (hz.ne_zero i)
  have h_ne_zero_684 : O.valuation a ≠ 0 := O.valuation.ne_zero_iff.2 ha0
  have h_le_1258 : ∀ l, p.coeff l ≠ 0 → ∃ α ≤ h, O.valuation (c l) = O.valuation (z i) ^ α := by
    intro l hl
    obtain ⟨α, c', hα, he, hb, hX⟩ := plane_point_data.exists_factor_lowest_power i hl (hpb l)
    refine ⟨α, hα, ?_⟩
    simp only [hc, he, map_mul, map_pow, aeval_X]
    rw [hO.2.2 c' hb hX, mul_one]
  have hsum : ∑ l ∈ Finset.range (D + 1), c l * a ^ l = 0 := by
    have h1 := hpa
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le)] at h1
    simpa [Polynomial.coeff_map, hc] using h1
  have hex : ∃ l, p.coeff l ≠ 0 := by
    obtain ⟨l, hl⟩ := hpX
    exact ⟨l, fun h0 => hl (by rw [h0]; exact dvd_zero _)⟩
  set k₀ := Nat.find hex
  have h_ne_zero_967 : p.coeff k₀ ≠ 0 := Nat.find_spec hex
  have h_le_7958 : k₀ ≤ D := Polynomial.le_natDegree_of_ne_zero h_ne_zero_967
  refine ⟨fun h_mem_745 => ?_, fun hav => ?_⟩
  ·
    have hbelow : ∀ l < k₀, c l = 0 := fun l hl => by
      have h0 : p.coeff l = 0 := not_not.mp (Nat.find_min hex hl)
      simp [hc, h0]
    set T := ∑ l ∈ Finset.Ico (k₀ + 1) (D + 1), c l * a ^ (l - (k₀ + 1)) with hT
    have hei_109 : ∑ l ∈ Finset.range k₀, c l * a ^ l = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hbelow l (Finset.mem_range.1 hl), zero_mul]
    have h_mem_1543 : a ^ k₀ * (c k₀ + a * T) = ∑ l ∈ Finset.range (D + 1), c l * a ^ l := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le h_le_7958), hei_109, zero_add,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k₀ < D + 1), hT, Finset.mul_sum, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ico] at hl
        have ten_101 : a ^ l = a ^ k₀ * a * a ^ (l - (k₀ + 1)) := by
          rw [← pow_succ, ← pow_add, Nat.add_sub_cancel' hl.1]
        rw [ten_101]
        ring
    obtain ⟨α, c', hα, he, hb', hX'⟩ := plane_point_data.exists_factor_lowest_power i h_ne_zero_967 (hpb k₀)
    have hu : O.valuation (aeval z c') = 1 := hO.2.2 c' hb' hX'
    have hu0 : aeval z c' ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
    have h_loc_24255 : c k₀ = z i ^ α * aeval z c' := by simp only [hc, he, map_mul, map_pow, aeval_X]
    have h_loc_6340 : c k₀ = -(a * T) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (h_mem_1543.trans hsum)).resolve_left (pow_ne_zero _ ha0))
    have h_loc_9731 : T ∈ O :=
      sum_mem fun l _ => mul_mem (plane_point_data.aeval_mem_of_integral_coeffs (S := O.toSubring) h_mem_1253 (p.coeff l)) (pow_mem h_mem_745 _)
    have h_mem_540 : (aeval z c')⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hα
    have h_loc_6159 : z i ^ α = -(a * T) * (aeval z c')⁻¹ := by
      rw [← h_loc_6340, h_loc_24255, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    have local_valuation_transfer_of_variable_family : z i ^ h / a = z i ^ r * (-T * (aeval z c')⁻¹) := by
      rw [div_eq_iff ha0, hr, pow_add, h_loc_6159]
      ring
    rw [local_valuation_transfer_of_variable_family]
    exact mul_mem (pow_mem (h_mem_1253 i) _) (mul_mem (neg_mem h_loc_9731) h_mem_540)
  ·
    have htv : ∀ l, O.valuation (c l * a ^ l) ≠ 0 →
        ∃ α, O.valuation (c l * a ^ l) = O.valuation (z i) ^ α * O.valuation a ^ l := by
      intro l hl
      have nonvanishing_on_closed_ball_of_frequently : p.coeff l ≠ 0 := fun h0 => hl (by simp [hc, h0])
      obtain ⟨α, -, wed_100⟩ := h_le_1258 l nonvanishing_on_closed_ball_of_frequently
      exact ⟨α, by rw [map_mul, map_pow, wed_100]⟩
    have hmem : k₀ ∈ Finset.range (D + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le h_le_7958)
    have h_ne_zero_928 : O.valuation (c k₀ * a ^ k₀) ≠ 0 := by
      obtain ⟨α, -, wed_100⟩ := h_le_1258 k₀ h_ne_zero_967
      rw [map_mul, map_pow, wed_100]
      exact mul_ne_zero (pow_ne_zero _ hzi) (pow_ne_zero _ h_ne_zero_684)
    obtain ⟨l₁, hl₁, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1))
      (fun l => O.valuation (c l * a ^ l)) ⟨k₀, hmem⟩
    have eva_108 : O.valuation (c l₁ * a ^ l₁) ≠ 0 := fun h0 =>
      h_ne_zero_928 (le_antisymm (h0 ▸ hmax k₀ hmem) zero_le')
    have htwo : ∃ l₂ ∈ Finset.range (D + 1), l₂ ≠ l₁ ∧
        O.valuation (c l₂ * a ^ l₂) = O.valuation (c l₁ * a ^ l₁) := by
      by_contra hno
      push_neg at hno
      have h1 := O.valuation.map_sum_eq_of_lt (f := fun l => c l * a ^ l) hl₁ fun l hl => by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
        exact lt_of_le_of_ne (hmax l hl.1) (hno l hl.1 hl.2)
      simp only [hsum, map_zero] at h1
      exact eva_108 h1.symm
    obtain ⟨l₂, -, hl₂, heq⟩ := htwo
    obtain ⟨α₁, h₁⟩ := htv l₁ eva_108
    obtain ⟨α₂, h₂⟩ := htv l₂ (heq ▸ eva_108)
    rcases lt_or_gt_of_ne hl₂ with hlt | hlt
    · exact ideal_growth_bound.exists_independent_configuration hzi h_ne_zero_684 hO.2.1.le hav hlt (h₂.symm.trans (heq.trans h₁))
    · exact ideal_growth_bound.exists_independent_configuration hzi h_ne_zero_684 hO.2.1.le hav hlt (h₁.symm.trans (heq.symm.trans h₂))

end w_arith.polynomial_submodule_integrality_condition

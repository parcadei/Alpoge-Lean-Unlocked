module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

private lemma two_mul_mem_lattice {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma mem_lattice_of_double_mem_odd_index (h_le_5208 : period_representatives_card_succ_mul_mem) {L L' : PeriodPair} {s : Finset ℂ}
    (h_loc_8005 : period_representatives L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (h_le_8449 : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := h_le_5208 L L' s h_loc_8005 x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) h_le_8449)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma half_period_sum_not_mem_lattice (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem meromorphic_weierstrass_identity : finite_product_condition := by
  intro h_le_5208 h_arg_8087 h_loc_4524 L L' s hle heven hs hinj hcov
  have h_loc_8005 : period_representatives L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have h_loc_13632 : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := half_period_sum_not_mem_lattice L
  have h_mem_1259 : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem h_loc_13632 h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c h_lt_1297 hc hc' ↦
    hc (mem_lattice_of_double_mem_odd_index h_le_5208 h_loc_8005 heven hc' h_lt_1297)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have bounded_integral_weighted_coeff : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (two_mul_mem_lattice h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (two_mul_mem_lattice (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ h_arg_8087 L L' s h_loc_8005 heven (z + c) (bounded_integral_weighted_coeff c hc)
  have h0 := h_arg_8087 L L' s h_loc_8005 heven z (by simpa using bounded_integral_weighted_coeff 0 (by simp))
  have height_bound_prod := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle h_loc_13632)))
    (hT b (hle h2b))) (hT (a + b) (hle h_mem_1259))
  have h_loc_5629 : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        period_invariant L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact h_loc_4524 L a b h_loc_13632 h2b ha hb hab (z + t) (hzt t ht)
  have hL := h_loc_4524 L a b h_loc_13632 h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := h_loc_4524 L' a b (hle h_loc_13632) (hle h2b) (hnot a h_loc_13632 ha) (hnot b h2b hb)
    (hnot (a + b) h_mem_1259 hab) z hz
  change period_invariant L' * _ = period_invariant L ^ _
  rw [← hL', pow_succ (period_invariant L) s.card,
    ← Finset.prod_const (b := period_invariant L), ← Finset.prod_congr rfl h_loc_5629, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -height_bound_prod

end Corollaries_1

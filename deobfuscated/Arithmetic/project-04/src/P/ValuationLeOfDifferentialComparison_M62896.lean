module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma order_neg_iff_one_lt_valuation (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    finite_place_order v x < 0 ↔ 1 < v.valuation F x := by
  by_cases hx : v.valuation F x = 0
  · simp [finite_place_order, hx]
  · rw [finite_place_order, neg_lt_zero, WithZero.lt_log_iff_exp_lt hx, WithZero.exp_zero]

private lemma finite_place_order_six_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ finite_place_order v (6 : F) := by
  have h : v.valuation F (6 : F) ≤ 1 := by
    exact_mod_cast v.valuation_le_one (K := F) (6 : 𝓞 F)
  rw [finite_place_order, neg_nonneg]
  by_cases h0 : v.valuation F (6 : F) = 0
  · simp [h0]
  · rwa [WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma valuation_le_of_differential_comparison {p : ℕ} (hp : p.Prime) {o r s : ℤ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ o → r ≤ 12 * (p - 1) * s)
    (h₁ : o < 0 → r ≤ (p - 1) * o ∨ p * r = -(p - 1) * o) :
    (p + 1) * (if o < 0 then 1 else 0) ≤ 2 * max (-o) 0 - r + 12 * (p - 1) * s := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h12 : 0 ≤ 12 * ((p : ℤ) - 1) * s := mul_nonneg (by linarith) hs
  split_ifs with ho
  · rw [max_eq_left (by omega)]
    rcases h₁ ho with h | h
    · nlinarith
    · have hcop : IsCoprime (p : ℤ) (p - 1) := ⟨1, -1, by ring⟩
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ -o := hcop.dvd_of_dvd_mul_left ⟨r, by linarith⟩
      have hr : r = (p - 1) * m := by
        refine mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) ?_
        rw [h, neg_mul, ← mul_neg, hm]
        ring
      have hm1 : 1 ≤ m := by nlinarith
      rw [hm, hr]
      nlinarith
  · rw [max_eq_right (by omega)]
    linarith [h₀ (by omega)]
private lemma arithmetic_height_le_of_embedding_bounds (hsum : dedekind_field_bound) {B : ℝ} {p : ℕ} {j ρ : F}
    (hp : p.Prime) (hρ : ρ ≠ 0) (h_loc_11950 : ∀ w, local_residue_condition p j ρ w)
    (h_loc_6245 : ∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) :
    arithmetic_height j ≤ 2 / (p + 1) * ht j + (|log B| + 12 + 12 * log 6) := by
  obtain ⟨h_loc_7991, -, h_loc_4860⟩ := hsum F j
  obtain ⟨h_loc_12017, h_loc_15259, -⟩ := hsum F ρ
  obtain ⟨h_loc_6684, h_loc_4043, -⟩ := hsum F 6
  have h_loc_4043 := h_loc_4043 (by norm_num)
  have h_loc_15259 := h_loc_15259 hρ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  set S := ((h_loc_7991.union h_loc_12017).union h_loc_6684).toFinset
  have hS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, f v ≠ 0 → finite_place_order v j ≠ 0 ∨ finite_place_order v ρ ≠ 0 ∨ finite_place_order v (6 : F) ≠ 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v wed_100 => by
      simp only [S, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
      rcases hf v wed_100 with h | h | h <;> tauto
  have h_loc_2084 : ∑ᶠ (v) (_ : 1 < v.valuation F j), L v =
      ∑ v ∈ S, if finite_place_order v j < 0 then L v else 0 := by
    simp_rw [finsum_eq_if, ← order_neg_iff_one_lt_valuation]
    refine hS _ fun v wed_100 => Or.inl ?_
    split_ifs at wed_100 with h
    · exact h.ne
    · exact absurd rfl wed_100
  have h_loc_8672 : ∑ᶠ v, max (-(finite_place_order v j : ℝ)) 0 * L v = ∑ v ∈ S, max (-(finite_place_order v j : ℝ)) 0 * L v :=
    hS _ fun v wed_100 => Or.inl fun h => wed_100 (by simp [h])
  have h_loc_10469 : ∑ᶠ v, (finite_place_order v ρ : ℝ) * L v = ∑ v ∈ S, (finite_place_order v ρ : ℝ) * L v :=
    hS _ fun v wed_100 => Or.inr (Or.inl fun h => wed_100 (by simp [h]))
  have h_loc_24659 : ∑ᶠ v, (finite_place_order v (6 : F) : ℝ) * L v = ∑ v ∈ S, (finite_place_order v (6 : F) : ℝ) * L v :=
    hS _ fun v wed_100 => Or.inr (Or.inr fun h => wed_100 (by simp [h]))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, ((p : ℝ) + 1) * (if finite_place_order v j < 0 then L v else 0) ≤
      2 * (max (-(finite_place_order v j : ℝ)) 0 * L v) - (finite_place_order v ρ : ℝ) * L v +
        12 * (p - 1) * ((finite_place_order v (6 : F) : ℝ) * L v) := by
    intro v
    have hz := Int.cast_le (R := ℝ).2 (valuation_le_of_differential_comparison hp (finite_place_order_six_nonneg v) (h_loc_11950 v).1 (h_loc_11950 v).2)
    push_cast at hz
    have := mul_le_mul_of_nonneg_right hz (hL v)
    split_ifs at this ⊢ <;> linarith
  have key := Finset.sum_le_sum fun v (_ : v ∈ S) => exists_ad_nilpotent_eigenvector_of_row_pairings v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← h_loc_2084, ← h_loc_8672, ← h_loc_10469, ← h_loc_24659, h_loc_4043, h_loc_15259] at key
  set d : ℝ := (finrank ℚ F : ℝ) with h_arg_11332
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hcard : ∀ c : ℝ, ∑ _σ : F →+* ℂ, c = d * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have abv_100 : ∑ σ : F →+* ℂ, log ‖σ 6‖ = d * log 6 := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_ofNat]
    norm_num
  have hσ : ∀ σ : F →+* ℂ, -log ‖σ ρ‖ ≤ log B + 12 * log p + log (max 1 ‖σ j‖) := by
    intro σ
    have hn : 0 < ‖σ ρ‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hρ)
    have hM : 0 < max 1 ‖σ j‖ := lt_max_of_lt_left one_pos
    have hpp : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos (Nat.cast_pos.2 hp.pos) 12
    have hX : 0 < (p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖) := mul_pos hpp (mul_pos hM hn)
    have h1 : 1 ≤ B * ((p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖)) := by
      simpa only [mul_assoc] using h_loc_6245 σ
    have hB : 0 < B := (pos_iff_pos_of_mul_pos (one_pos.trans_le h1)).2 hX
    have exh_100 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hB.ne' hX.ne', Real.log_mul hpp.ne' (mul_pos hM hn).ne',
      Real.log_mul hM.ne' hn.ne', Real.log_pow] at exh_100
    push_cast at exh_100
    linarith
  have h_loc_21028 : -∑ σ : F →+* ℂ, log ‖σ ρ‖ ≤
      d * (log B + 12 * log p) + ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by linarith [hσ σ]
  have h_le_602 : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h_le_7154 : log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_loc_3459 : 0 ≤ log (6 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : log B + 12 * log p + 12 * (p - 1) * log 6 ≤
      (p + 1) * (|log B| + 12 + 12 * log 6) := by
    nlinarith [le_abs_self (log B), abs_nonneg (log B)]
  have h_loc_1026 := mul_le_mul_of_nonneg_left hK hd.le
  rw [abv_100] at key
  rw [arithmetic_height, ht, ← h_arg_11332, div_le_iff₀ hd]
  have hsplit : (2 / ((p : ℝ) + 1) * (Height.logHeight₁ j / d) + (|log B| + 12 + 12 * log 6)) *
      d = (2 * Height.logHeight₁ j + d * ((p + 1) * (|log B| + 12 + 12 * log 6))) / (p + 1) := by
    field_simp
  rw [hsplit, le_div_iff₀ (by positivity)]
  nlinarith

private lemma log_constant_le_arithmetic_bound :
    |log (weierstrass_power_of_two_bound : ℝ)| + 12 + 12 * log 6 ≤ combined_arithmetic_bound := by
  have h_le_5537 : log (weierstrass_power_of_two_bound : ℝ) = 62 * log 2 := by
    rw [weierstrass_power_of_two_bound, Nat.cast_pow, Real.log_pow]
    norm_num
  have abv_100 : log ((6 : ℝ) ^ 12) ≤ log ((2 : ℝ) ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at abv_100
  have h2 := Real.log_two_lt_d9
  rw [h_le_5537, abs_of_pos (by positivity), combined_arithmetic_bound]
  push_cast at abv_100 ⊢
  linarith

theorem dedekind_curve_local_estimate : dedekind_curve_local_hypothesis := by
  intro hsum F _ _ p j ρ hp _ hρ h_loc_11950 h_loc_6245
  refine (arithmetic_height_le_of_embedding_bounds hsum hp hρ h_loc_11950 h_loc_6245).trans ?_
  gcongr
  exact log_constant_le_arithmetic_bound

end Corollaries_1.WeierstrassArithmetic_3

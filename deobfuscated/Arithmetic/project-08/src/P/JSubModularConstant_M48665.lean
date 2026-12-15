module
public import P.MatrixOrbitCondition_M22951
import P.OnePointOrderMul_M19705

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module Corollaries_1.NumberFieldRamification

section FixedPairDecomposition

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem j_sub_modular_constant (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jInv_1 W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [jInv_1, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem log_constants_le_log_prime {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have h_le_825 : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem weierstrass_arithmetic_height_bound (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hlo_110 : W.c₄ ≠ 0)
    (h_loc_21023 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    logarithmicRadical_1 (jInv_1 W / 1728) ≤ 5 / 6 * ht (jInv_1 W) + arithmetic_height (jInv_1 W) + weierstrass_prime_weight W p 2 +
      weierstrass_prime_weight W p 3 + 20 * log p := by
  classical
  have hj : jInv_1 W ≠ 0 := div_ne_zero (pow_ne_zero 3 hlo_110) hΔ
  have hj1 : jInv_1 W - 1728 ≠ 0 := by
    rw [j_sub_modular_constant W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_loc_21023) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_loc_6545 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv_1 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have h_loc_13720 : jInv_1 W / 1728 - 1 = (jInv_1 W - 1728) / 1728 := by field_simp
  have hx1 : jInv_1 W / 1728 - 1 ≠ 0 := by rw [h_loc_13720]; exact div_ne_zero hj1 h1728
  set T := prime_support (jInv_1 W) ∪ prime_support (jInv_1 W - 1728) ∪ prime_support (6 * p : F) ∪
    prime_support W.Δ ∪ prime_support (1728 : F) with hT
  have mem_of_commutator_vanishes : ∀ v, (finite_place_order v (jInv_1 W) ≠ 0 ∨ finite_place_order v (jInv_1 W - 1728) ≠ 0 ∨
      finite_place_order v (6 * p : F) ≠ 0 ∨ finite_place_order v W.Δ ≠ 0 ∨ finite_place_order v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, mem_valuation_support_iff hj, mem_valuation_support_iff hj1,
      mem_valuation_support_iff h_loc_6545, mem_valuation_support_iff hΔ, mem_valuation_support_iff h1728, ne_eq,
      reduced_evaluation_eq_one_iff v hj, reduced_evaluation_eq_one_iff v hj1, reduced_evaluation_eq_one_iff v h_loc_6545,
      reduced_evaluation_eq_one_iff v hΔ, reduced_evaluation_eq_one_iff v h1728]
    tauto
  have lift_variable_index : ∀ v, finite_place_order v (jInv_1 W) = 3 * finite_place_order v W.c₄ - finite_place_order v W.Δ := fun v => by
    rw [jInv_1, finite_place_order_div v (pow_ne_zero 3 hlo_110) hΔ, finite_place_order_pow_3 v hlo_110]; push_cast; ring
  have h_loc_3334 : ∀ v, finite_place_order v (jInv_1 W - 1728) = 2 * finite_place_order v W.c₆ - finite_place_order v W.Δ := fun v => by
    rw [j_sub_modular_constant W hΔ, finite_place_order_div v (pow_ne_zero 2 h_loc_21023) hΔ, finite_place_order_pow_3 v h_loc_21023]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have hlo_200 : ∀ v, 0 ≤ l v := fun v => (log_abs_norm_pos_1 v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv_1 W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ finite_place_order v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ finite_place_order v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (finite_place_order v (jInv_1 W) : ℝ) * l v) +
        1 / 2 * (max 0 (finite_place_order v (jInv_1 W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := hlo_200 v
    have iterate_five_apply : 0 ≤ 1 / 3 * (max 0 (finite_place_order v (jInv_1 W) : ℝ) * l v) +
        1 / 2 * (max 0 (finite_place_order v (jInv_1 W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv_1 W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ finite_place_order v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ finite_place_order v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (finite_place_order v (jInv_1 W) : ℝ) * l v) +
          1 / 2 * (max 0 (finite_place_order v (jInv_1 W - 1728) : ℝ) * l v) := by
      intro hN hA hB finite_group_eq matrix_geometry_identity
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_le_7255 : 0 ≤ finite_place_order v (jInv_1 W) := by
        rw [← valuation_le_one_iff_of_lies_above v hj]; exact not_lt.mp hB
      have h_loc_16037 : ((2 : ℕ) : ℤ) ∣ finite_place_order v W.Δ := by by_contra h; exact finite_group_eq ⟨hA', h_le_7255, h⟩
      have h_loc_23541 : ((3 : ℕ) : ℤ) ∣ finite_place_order v W.Δ := by by_contra h; exact matrix_geometry_identity ⟨hA', h_le_7255, h⟩
      have order_dvd_two_pow := (reduced_evaluation_eq_one_iff v h_loc_6545).mp hA'
      obtain ⟨h_loc_8126, -⟩ := order_factors_of_six_mul v hp.ne_zero order_dvd_two_pow
      have hs := min_order_le_order_sub_1 v hj h1728 hj1
      rw [h_loc_8126] at hs
      have hN' : finite_place_order v (jInv_1 W) ≠ 0 ∨ finite_place_order v (jInv_1 W - 1728) ≠ 0 := by
        rw [ne_eq, reduced_evaluation_eq_one_iff v hx, finite_place_order_div v hj h1728, h_loc_8126, ne_eq,
          reduced_evaluation_eq_one_iff v hx1, h_loc_13720, finite_place_order_div v hj1 h1728, h_loc_8126] at hN
        omega
      have abv_100 : (6 : ℤ) ≤ 2 * finite_place_order v (jInv_1 W) + 3 * finite_place_order v (jInv_1 W - 1728) := by
        have := lift_variable_index v; have := h_loc_3334 v
        push_cast at h_loc_16037 h_loc_23541
        omega
      have h_loc_10862 : (6 : ℝ) ≤ 2 * max 0 (finite_place_order v (jInv_1 W) : ℝ) +
          3 * max 0 (finite_place_order v (jInv_1 W - 1728) : ℝ) := by
        have m1 : (finite_place_order v (jInv_1 W) : ℝ) ≤ max 0 (finite_place_order v (jInv_1 W) : ℝ) := le_max_right _ _
        have dot_product_singleton_words : (finite_place_order v (jInv_1 W - 1728) : ℝ) ≤ max 0 (finite_place_order v (jInv_1 W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (finite_place_order v (jInv_1 W) : ℝ) + 3 * (finite_place_order v (jInv_1 W - 1728) : ℝ) := by
          exact_mod_cast abv_100
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h_loc_10862 hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have finite_sequence_average : logarithmicRadical_1 (jInv_1 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical_1, div_mul_cancel₀ _ hd.ne']
    refine sum_log_norm_eq_sum_indicator _ T fun v h => mem_of_commutator_vanishes v ?_
    rw [ne_eq, reduced_evaluation_eq_one_iff v hx, finite_place_order_div v hj h1728, ne_eq,
      reduced_evaluation_eq_one_iff v hx1, h_loc_13720, finite_place_order_div v hj1 h1728] at h
    omega
  have lower_block_projection_1 : arithmetic_height (jInv_1 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv_1 W) then l v else 0) := by
    rw [arithmetic_height, div_mul_cancel₀ _ hd.ne']
    refine sum_log_norm_eq_sum_indicator _ T fun v h => mem_of_commutator_vanishes v (Or.inl ?_)
    rw [one_lt_valuation_div_iff v hj] at h; omega
  have affine_product_remainder_le : ∀ e : ℕ, 0 < e → weierstrass_prime_weight W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧ ¬ (e : ℤ) ∣ finite_place_order v W.Δ
        then l v else 0) := by
    intro e _
    rw [weierstrass_prime_weight, div_mul_cancel₀ _ hd.ne']
    refine sum_log_norm_eq_sum_indicator _ T fun v h => mem_of_commutator_vanishes v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have coordinate_row_pairing : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := weighted_local_order_le_height h_loc_6545 T fun v h => mem_of_commutator_vanishes v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, reduced_evaluation_eq_one_iff v h_loc_6545] at h))))
    have h_loc_6924 : ht (6 * p : F) = log (6 * p) := by
      have := height_nat_cast_2 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_loc_6924] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, reduced_evaluation_eq_one_iff v h_loc_6545] at h
      have := finite_place_order_nat_cast_nonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (finite_place_order v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ finite_place_order v (6 * p : F)))
      have := hlo_200 v; nlinarith
    · have := hlo_200 v; positivity
  have h_loc_13420 := weighted_local_order_le_height hj T fun v h => mem_of_commutator_vanishes v (Or.inl
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff v hj] at h))
  have h_loc_23322 := weighted_local_order_le_height hj1 T fun v h => mem_of_commutator_vanishes v (Or.inr (Or.inl
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff v hj1] at h)))
  have hsub := height_sub_le_1 (jInv_1 W) (1728 : F)
  have h_loc_14116 : ht (1728 : F) = log 1728 := by
    have := height_nat_cast_2 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← finite_sequence_average, ← lower_block_projection_1, ← affine_product_remainder_le 2 (by norm_num), ← affine_product_remainder_le 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := log_constants_le_log_prime h5
  have h_loc_16621 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := ht_nonneg_of_number_field (jInv_1 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, coordinate_row_pairing, h_loc_13420, h_loc_23322, hsub, h_loc_14116]


end FixedPairDecomposition

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem log_radical_j_div_le (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (hlo_110 : W.c₄ ≠ 0) (h_loc_21023 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : elliptic_prime_power_condition W p k) :
    logarithmicRadical_1 (jInv_1 W / 1728) ≤ 23 / 24 * ht (jInv_1 W) + arithmetic_height (jInv_1 W) +
      (if k = 10 then weierstrass_prime_weight W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, h_arg_5565, iA, y, hcyc, hy, hfin, h_loc_1904⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : jInv_1 W ≠ 0 := div_ne_zero (pow_ne_zero 3 hlo_110) hΔ
  have hj1 : jInv_1 W - 1728 ≠ 0 := by
    rw [j_sub_modular_constant W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_loc_21023) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_loc_6545 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv_1 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have h_loc_13720 : jInv_1 W / 1728 - 1 = (jInv_1 W - 1728) / 1728 := by field_simp
  have hx1 : jInv_1 W / 1728 - 1 ≠ 0 := by rw [h_loc_13720]; exact div_ne_zero hj1 h1728
  set T := prime_support (jInv_1 W) ∪ prime_support (jInv_1 W - 1728) ∪ prime_support (6 * p : F) ∪
    prime_support W.Δ ∪ prime_support (1728 : F) with hT
  have mem_of_commutator_vanishes : ∀ v, (finite_place_order v (jInv_1 W) ≠ 0 ∨ finite_place_order v (jInv_1 W - 1728) ≠ 0 ∨
      finite_place_order v (6 * p : F) ≠ 0 ∨ finite_place_order v W.Δ ≠ 0 ∨ finite_place_order v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, mem_valuation_support_iff hj, mem_valuation_support_iff hj1,
      mem_valuation_support_iff h_loc_6545, mem_valuation_support_iff hΔ, mem_valuation_support_iff h1728, ne_eq,
      reduced_evaluation_eq_one_iff v hj, reduced_evaluation_eq_one_iff v hj1, reduced_evaluation_eq_one_iff v h_loc_6545,
      reduced_evaluation_eq_one_iff v hΔ, reduced_evaluation_eq_one_iff v h1728]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have hlo_200 : ∀ v, 0 ≤ l v := fun v => (log_abs_norm_pos_1 v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ finite_place_order v (jInv_1 W) ∧ (finite_place_order v (jInv_1 W) ≠ 0 ∨ finite_place_order v (jInv_1 W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ finite_place_order v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv_1 W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ finite_place_order v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := hlo_200 v
    have fin : v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv_1 W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ finite_place_order v W.Δ)) → E v := by
      intro hN hA hB matrix_geometry_identity
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_le_7255 : 0 ≤ finite_place_order v (jInv_1 W) := by
        rw [← valuation_le_one_iff_of_lies_above v hj]; exact not_lt.mp hB
      have order_dvd_two_pow := (reduced_evaluation_eq_one_iff v h_loc_6545).mp hA'
      obtain ⟨h_loc_8126, -⟩ := order_factors_of_six_mul v hp.ne_zero order_dvd_two_pow
      refine ⟨hA', h_le_7255, ?_, fun hlo_156 => ?_⟩
      · rw [ne_eq, reduced_evaluation_eq_one_iff v hx, finite_place_order_div v hj h1728, h_loc_8126, ne_eq,
          reduced_evaluation_eq_one_iff v hx1, h_loc_13720, finite_place_order_div v hj1 h1728, h_loc_8126] at hN
        omega
      · by_contra h3
        exact matrix_geometry_identity ⟨hlo_156, hA', h_le_7255, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have finite_sequence_average : logarithmicRadical_1 (jInv_1 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical_1, div_mul_cancel₀ _ hd.ne']
    refine sum_log_norm_eq_sum_indicator _ T fun v h => mem_of_commutator_vanishes v ?_
    rw [ne_eq, reduced_evaluation_eq_one_iff v hx, finite_place_order_div v hj h1728, ne_eq,
      reduced_evaluation_eq_one_iff v hx1, h_loc_13720, finite_place_order_div v hj1 h1728] at h
    omega
  have lower_block_projection_1 : arithmetic_height (jInv_1 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv_1 W) then l v else 0) := by
    rw [arithmetic_height, div_mul_cancel₀ _ hd.ne']
    refine sum_log_norm_eq_sum_indicator _ T fun v h => mem_of_commutator_vanishes v (Or.inl ?_)
    rw [one_lt_valuation_div_iff v hj] at h; omega
  have h_loc_23686 : (if k = 10 then weierstrass_prime_weight W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ finite_place_order v (jInv_1 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ finite_place_order v W.Δ) then l v else 0) := by
    by_cases hlo_156 : k = 10
    · simp only [hlo_156, true_and, ↓reduceIte]
      rw [weierstrass_prime_weight, div_mul_cancel₀ _ hd.ne']
      refine sum_log_norm_eq_sum_indicator _ T fun v h => mem_of_commutator_vanishes v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [hlo_156]
  have coordinate_row_pairing : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := weighted_local_order_le_height h_loc_6545 T fun v h => mem_of_commutator_vanishes v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, reduced_evaluation_eq_one_iff v h_loc_6545] at h))))
    have h_loc_6924 : ht (6 * p : F) = log (6 * p) := by
      have := height_nat_cast_2 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_loc_6924] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, reduced_evaluation_eq_one_iff v h_loc_6545] at h
      have := finite_place_order_nat_cast_nonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (finite_place_order v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ finite_place_order v (6 * p : F)))
      have := hlo_200 v; nlinarith
    · have := hlo_200 v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v wed_100
    have abv_100 := (reduced_evaluation_eq_one_iff v h_loc_6545).mp (Finset.mem_filter.mp wed_100).2.1
    exact (reduced_evaluation_eq_one_iff v hp0).mpr (order_factors_of_six_mul v hp.ne_zero abv_100).2
  have hlo_133 : ∑ w ∈ primes_above L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [sum_primes_above, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v wed_100 => sum_log_norm_primes_above (p := p) v (hSp v wed_100)
  have blo_104 : algebraMap F L (jInv_1 W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [jInv_1, map_div₀, map_pow]
  have hJ1 : algebraMap F L (jInv_1 W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, j_sub_modular_constant W hΔ, map_div₀, map_pow]
  have h_loc_4271 := unimodular_tuple_estimate_1 (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (jInv_1 W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr hlo_110)
    ((map_ne_zero _).mpr h_loc_21023) hy blo_104 hJ1 (fun w => hfin w) (fun σ => h_loc_1904 σ)
    (primes_above L S) (by
      intro w hw
      obtain ⟨v, wed_100, hwv⟩ := mem_primes_above_iff.mp hw
      obtain ⟨-, h_loc_24243⟩ := Finset.mem_filter.mp wed_100
      obtain ⟨h_loc_13954, h_ne_41, h_loc_22300, h_arg_11376⟩ := h_loc_24243
      have he := ramification_idx_ne_zero v w hwv
      have lie_bracket_eq_zero_of_ne : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have eval_zero_combination_eq_sq : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (jInv_1 W) - 1728 = algebraMap F L (jInv_1 W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [eval_zero_combination_eq_sq, finite_place_order_algebra_map v w hwv h_loc_6545, (reduced_evaluation_eq_one_iff v h_loc_6545).mp h_loc_13954, mul_zero,
        finite_place_order_algebra_map v w hwv hj, e1, finite_place_order_algebra_map v w hwv hj1,
        finite_place_order_algebra_map v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) h_ne_41, ?_, fun hlo_156 => dvd_mul_of_dvd_right (h_arg_11376 hlo_156) _⟩
      rcases h_loc_22300 with h | h
      · exact Or.inl (mul_ne_zero lie_bracket_eq_zero_of_ne h)
      · exact Or.inr (mul_ne_zero lie_bracket_eq_zero_of_ne h))
  rw [hlo_133, height_algebra_map, ← Module.finrank_mul_finrank ℚ F L] at h_loc_4271
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have h_mem_2436 : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have h_le_5541 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (jInv_1 W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← h_mem_2436]
    push_cast at h_loc_4271
    have := h_loc_4271
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← finite_sequence_average, ← lower_block_projection_1, ← h_loc_23686] at hsum
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := log_constants_le_log_prime h5
  have h_loc_16621 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := ht_nonneg_of_number_field (jInv_1 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, coordinate_row_pairing, h_le_5541]

end Theta

theorem weierstrass_integrality : normalized_j_radical_bound := by
  intro F _ _ W p hΔ hlo_110 h_loc_21023 hp h5
  refine ⟨weierstrass_arithmetic_height_bound W p hΔ hlo_110 h_loc_21023 hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := log_radical_j_div_le W p 2 (Or.inl rfl) hΔ hlo_110 h_loc_21023 hp h5 hθ
    simpa using this
  · have := log_radical_j_div_le W p 10 (Or.inr rfl) hΔ hlo_110 h_loc_21023 hp h5 hθ
    simpa using this

end Corollaries_1

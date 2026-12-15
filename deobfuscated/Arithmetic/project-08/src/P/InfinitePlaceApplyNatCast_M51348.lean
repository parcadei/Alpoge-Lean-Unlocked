module
public import P.TorsionValue_M53530
public import P.FinitePlaceValuationNatCastLeOne_M74666

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 WeierstrassBadReduction IsDedekindDomain NumberField Real Module
open scoped Classical

private theorem place_extension_comparison {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ)
    (hp : 13 ≤ p) (x y : F) (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L)
    (hr : ∀ i, r i ≠ 0) (hx : algebraMap F L x = r 0 + r 1) (hy : algebraMap F L y = r 0 * r 1)
    (hloc : ∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ finite_place_order P (algebraMap F L (jInv_1 W)) → finite_place_order P (r i) ≤ 12 * (p - 1) * finite_place_order P (6 : L)) ∧
        (finite_place_order P (algebraMap F L (jInv_1 W)) < 0 →
          finite_place_order P (r i) ≤ (p - 1) * finite_place_order P (algebraMap F L (jInv_1 W)) ∨
          p * finite_place_order P (r i) = -(p - 1) * finite_place_order P (algebraMap F L (jInv_1 W))))
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv_1 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv_1 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * finite_place_order w (jInv_1 W) ≤ 12 * finite_place_order w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (w : HeightOneSpectrum (𝓞 F)) :
    finite_place_order w y + ((p : ℤ) - 2) * max 0 (-finite_place_order w (jInv_1 W)) ≤
      24 * p * finite_place_order w ((6 : ℕ) : F) + finite_place_order w (p : F) := by
  obtain ⟨P, e, he, h_loc_2631⟩ := exists_extension_of_finite_place (L := L) w
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have hpz : (13 : ℤ) ≤ p := by exact_mod_cast hp
  have h_lt_176 : (0 : ℤ) < e := by exact_mod_cast he
  have abv_100 : 0 ≤ finite_place_order w ((6 : ℕ) : F) := finite_place_order_nat_cast_nonneg w 6
  have hpo : 0 ≤ finite_place_order w (p : F) := finite_place_order_nat_cast_nonneg w p
  set O := finite_place_order w (jInv_1 W) with hO
  set a := finite_place_order P (r 0) with ha
  set b := finite_place_order P (r 1) with hb
  have hab : (e : ℤ) * finite_place_order w y = a + b := by
    rw [← (h_loc_2631 y).2, hy, one_point_order_mul P (hr 0) (hr 1)]
  have h_loc_1105 : finite_place_order P (algebraMap F L (jInv_1 W)) = e * O := (h_loc_2631 _).2
  have h_loc_8638 : finite_place_order P (6 : L) = e * finite_place_order w ((6 : ℕ) : F) := by
    rw [← (h_loc_2631 _).2, map_natCast]
    norm_num
  rcases le_or_gt 0 O with h_loc_3051 | h_loc_3051
  · have hj0 : 0 ≤ finite_place_order P (algebraMap F L (jInv_1 W)) := by rw [h_loc_1105]; positivity
    have ha' := (hloc P 0).1 hj0
    have hb' := (hloc P 1).1 hj0
    rw [h_loc_8638, ← ha] at ha'
    rw [h_loc_8638, ← hb] at hb'
    have hm : max 0 (-O) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have key : (e : ℤ) * finite_place_order w y ≤ e * (24 * (p - 1) * finite_place_order w ((6 : ℕ) : F)) := by
      rw [hab]; nlinarith
    have := le_of_mul_le_mul_left key h_lt_176
    nlinarith
  · have h_lt_77 : finite_place_order P (algebraMap F L (jInv_1 W)) < 0 := by
      rw [h_loc_1105]; exact mul_neg_of_pos_of_neg h_lt_176 h_loc_3051
    have ha' := (hloc P 0).2 h_lt_77
    have hb' := (hloc P 1).2 h_lt_77
    rw [h_loc_1105, ← ha] at ha'
    rw [h_loc_1105, ← hb] at hb'
    set E := (e : ℤ) * O with hE
    have hm : max 0 (-O) = -O := max_eq_right (by linarith)
    rw [hm]
    have h_mem_1483 : (e : ℤ) * O < 0 := mul_neg_of_pos_of_neg h_lt_176 h_loc_3051
    have h_loc_18716 : (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w.valuation F x < 1 ∧ w.valuation F y < 1 := by
      rintro ⟨h0, h_loc_21736⟩
      have hpa : 0 < a := by nlinarith
      have hpb : 0 < b := by nlinarith
      have v0 := (order_pos_iff_valuation_lt_one P (hr 0)).1 hpa
      have v1 := (order_pos_iff_valuation_lt_one P (hr 1)).1 hpb
      refine ⟨?_, ?_⟩
      · have hxv : P.valuation L (algebraMap F L x) < 1 := by
          rw [hx]; exact Valuation.map_add_lt _ v0 v1
        rw [(h_loc_2631 x).1] at hxv
        exact (pow_lt_one_iff he.ne').mp hxv
      · have : 0 < finite_place_order w y := by
          have : 0 < (e : ℤ) * finite_place_order w y := by rw [hab]; linarith
          exact pos_of_mul_pos_right this h_lt_176.le
        exact (order_pos_iff_valuation_lt_one w hy0).1 this
    have h_ne_41 : 1 < w.valuation F (jInv_1 W) := (order_neg_iff_one_lt_valuation w _).1 h_loc_3051
    have canon : ¬ (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        finite_place_order w y + (p - 2) * -O ≤ 24 * p * finite_place_order w ((6 : ℕ) : F) + finite_place_order w (p : F) := by
      intro hnot
      have key : (p : ℤ) * (e * finite_place_order w y) ≤ p * ((p - 2) * (e * O)) := by
        rw [hab]
        have hp0 : (0 : ℤ) ≤ p := by linarith
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · have s : a + b ≤ (p - 2) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left s hp0
        · nlinarith [mul_le_mul_of_nonneg_left ha' hp0]
        · nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
        · exact absurd ⟨ha', hb'⟩ hnot
      have mul_106 := le_of_mul_le_mul_left key (by linarith)
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (e : ℤ) * finite_place_order w y ≤ e * ((p - 2) * O) := by linarith
      have := le_of_mul_le_mul_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_lt_176
      nlinarith
    rcases (finite_place_valuation_nat_cast_le_one w p).lt_or_eq with wed_100 | wed_100
    · rcases h2 w h_ne_41 wed_100 with h_loc_11950 | hnc
      ·
        have mem_level_three_of_related : a ≤ -(e * O) := by
          rcases ha' with ha' | ha'
          · nlinarith
          · nlinarith
        have analytic_growth_bound_of_local_estimates : b ≤ -(e * O) := by
          rcases hb' with hb' | hb'
          · nlinarith
          · nlinarith
        have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (e : ℤ) * finite_place_order w y ≤ e * (-2 * O) := by rw [hab]; linarith
        have scaled_product_le_scaled_sq := le_of_mul_le_mul_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_lt_176
        have connected_invariant_open_comparison : 12 * ((p : ℤ) * -O) ≤ 12 * finite_place_order w (p : F) := by nlinarith
        nlinarith
      · exact canon (fun h => hnc (h_loc_18716 h))
    · exact canon (fun h => h1 w h_ne_41 wed_100 (h_loc_18716 h))
private theorem archimedean_root_log_bound {F : Type} [Field F] (p : ℕ) (j x y : F)
    (hy : y ≠ 0)
    (φ : F →+* ℂ)
    (h3 : ∀ r : ℂ, r ^ 2 - φ x * r + φ y = 0 → -log (max 1 ‖φ j‖) - 24 * log p - 1000 ≤ log ‖r‖)
    (h4 : log (max 1 ‖φ j‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ j‖) - 10) ≤ log ‖r‖ + 20 * log p) :
    ((p : ℝ) - 2) * log (max 1 ‖φ j‖) - (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000) ≤
      log ‖φ y‖ := by
  have blo_104 : 0 ≤ log (max 1 ‖φ j‖) := Real.log_nonneg (le_max_left _ _)
  have hL : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB : 0 ≤ 8 * (p : ℝ) * log p ^ 20 := by positivity
  have h_loc_4094 : φ y ≠ 0 := (map_ne_zero φ).2 hy
  have split : ∀ s : ℂ, s ^ 2 - φ x * s + φ y = 0 →
      log ‖φ y‖ = log ‖s‖ + log ‖φ x - s‖ ∧ (φ x - s) ^ 2 - φ x * (φ x - s) + φ y = 0 := by
    intro s hs
    have e1 : φ y = s * (φ x - s) := by linear_combination hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e1
      exact h_loc_4094 e1
    have hs1 : φ x - s ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact h_loc_4094 e1
    refine ⟨?_, by linear_combination hs⟩
    rw [e1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs0) (norm_ne_zero_iff.2 hs1)]
  rcases h4 with h_loc_18716 | ⟨s, hs, h_loc_15676⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 - φ x * s + φ y = 0 := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-φ x) (φ y))
      obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
      exact ⟨s, by linear_combination hs⟩
    obtain ⟨e, hs'⟩ := split s hs
    have a1 := h3 s hs
    have a2 := h3 _ hs'
    have : (p : ℝ) * log (max 1 ‖φ j‖) ≤ p * (8 * log p ^ 20) :=
      mul_le_mul_of_nonneg_left h_loc_18716 hp0
    nlinarith
  · obtain ⟨e, hs'⟩ := split s hs
    have a2 := h3 _ hs'
    nlinarith

private theorem log_max_one_eq_pos_log {t : ℝ} (ht : 0 ≤ t) : log (max 1 t) = log⁺ t := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog, max_eq_left (Real.log_nonpos ht h)]
  · rw [max_eq_right h, Real.posLog, max_eq_right (Real.log_nonneg h)]

private theorem infinite_place_apply_nat_cast {F : Type} [Field F] (v : InfinitePlace F)
    (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem sum_order_log_norm_nat {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 F), (finite_place_order w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ F * log n := by
  rw [← finite_order_log_norm_sum (by exact_mod_cast hn : (n : F) ≠ 0)]
  simp_rw [infinite_place_apply_nat_cast]
  rw [← Finset.sum_mul, sum_infinite_multiplicities]

private theorem finite_order_height_estimate {F : Type} [Field F] [NumberField F] (j y : F) (hy : y ≠ 0)
    (c' k : ℤ)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (B : ℝ)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 F),
      finite_place_order w y + c' * max 0 (-finite_place_order w j) ≤ k * finite_place_order w (m : F) + finite_place_order w (n : F))
    (hinf : ∀ v : InfinitePlace F, (c' : ℝ) * log⁺ (v j) - B ≤ log (v y)) :
    (c' : ℝ) * Height.logHeight₁ j ≤ finrank ℚ F * (B + k * log m + log n) := by
  have lie_103 : ∀ w : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
    fun w => Real.log_natCast_nonneg _
  have fin := (((finite_support_place_order_1 y).union (finite_support_place_order_1 j)).union
    ((finite_support_place_order_1 (m : F)).union (finite_support_place_order_1 (n : F))))
  set S := fin.toFinset with hS
  have out : ∀ (z : F) (w : HeightOneSpectrum (𝓞 F)), z = y ∨ z = j ∨ z = (m : F) ∨ z = (n : F) →
      w ∉ S → finite_place_order w z = 0 := by
    intro z w hz hw
    by_contra h
    apply hw
    rw [hS, Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have toS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ w ∉ S, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ S, f w := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h
    exact hw (hf w h)
  have specialize_coefficients := finite_order_log_norm_sum hy
  rw [toS _ (fun w hw => by rw [out y w (Or.inl rfl) hw]; simp)] at specialize_coefficients
  have em := sum_order_log_norm_nat (F := F) hm
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inl rfl))) hw]; simp)] at em
  have en := sum_order_log_norm_nat (F := F) hn
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inr rfl))) hw]; simp)] at en
  have common_divisor_coordinates := negative_order_log_sum_bound j
  rw [toS _ (fun w hw => by rw [out j w (Or.inr (Or.inl rfl)) hw]; simp)] at common_divisor_coordinates
  have hsum : ∑ w ∈ S, ((finite_place_order w y + c' * max 0 (-finite_place_order w j) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ w ∈ S, ((k * finite_place_order w (m : F) + finite_place_order w (n : F) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfin w) (lie_103 w)
  have l1 : ∑ w ∈ S, ((finite_place_order w y + c' * max 0 (-finite_place_order w j) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ S, (finite_place_order w y : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (c' : ℝ) * ∑ w ∈ S, ((max 0 (-finite_place_order w j) : ℤ) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have r1 : ∑ w ∈ S, ((k * finite_place_order w (m : F) + finite_place_order w (n : F) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      (k : ℝ) * ∑ w ∈ S, (finite_place_order w (m : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ S, (finite_place_order w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have h_loc_19043 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have exists_square_decomposition_of_quartic : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) =
      (c' : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v j) - B * finrank ℚ F := by
    rw [← sum_infinite_multiplicities, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [l1, r1, em, en] at hsum
  rw [exists_square_decomposition_of_quartic] at h_loc_19043
  rw [common_divisor_coordinates, mul_add]
  have eq : (k : ℝ) * (finrank ℚ F * log m) + finrank ℚ F * log n + B * finrank ℚ F =
      finrank ℚ F * (B + k * log m + log n) := by ring
  linarith

private theorem product_error_estimate {P L : ℝ} (hP : 100 ≤ P) (hL : 100 ≤ L) (hLP : L ≤ P) :
    8 * P * L ^ 20 + 10 * P + 48 * L + 2000 + 24 * P * log 6 + L ≤ (P - 2) * L ^ 21 := by
  have ht : 100 ≤ L ^ 20 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
  have h_loc_3459 : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have f1 : P * log 6 ≤ P * 5 := mul_le_mul_of_nonneg_left h_loc_3459 (by linarith)
  have f2 : P * 100 ≤ P * L ^ 20 := mul_le_mul_of_nonneg_left ht (by linarith)
  have map_ring_bifiltration_exp_mul_exp : (P - 2) * 100 * L ^ 20 ≤ (P - 2) * L * L ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)
  have lie_bracket_matrix_intertwine : 0 ≤ L ^ 20 * (90 * P - 200) := mul_nonneg (by positivity) (by linarith)
  have frame_difference_ne_zero : L ^ 21 = L * L ^ 20 := by ring
  rw [frame_difference_ne_zero]
  nlinarith

private def double_exponential_bound (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem degree_bound_eq_prime_bound : weierstrass_degree_bound_1 = double_exponential_bound 160 := rfl

private theorem prime_parameter_lower_bound (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ double_exponential_bound k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private theorem large_prime_bounds {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) :
    2 ^ 200 ≤ p ∧ (100 : ℝ) ≤ log p := by
  have h0 : 2 ^ 200 ≤ weierstrass_degree_bound_1 :=
    degree_bound_eq_prime_bound ▸ prime_parameter_lower_bound 160 (by norm_num)
  have h1 : 2 ^ 200 ≤ p := le_trans h0 hp
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h1
  have h3 : Real.exp 100 ≤ 2 ^ 200 := by
    have e : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 100 ≤ (3 : ℝ) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 100
      _ ≤ 2 ^ 200 := by norm_num
  calc (100 : ℝ) = log (Real.exp 100) := (Real.log_exp 100).symm
    _ ≤ log p := Real.log_le_log (Real.exp_pos 100) (h3.trans h2)

theorem number_field_polynomial_condition_117 : number_field_polynomial_condition_30 := by
  intro hloc F _ _ W p T x y hΔ hp hpc h_le_562 hxy h1 h2 h3 h4
  obtain ⟨h_le_1434, hL⟩ := large_prime_bounds hpc
  have h_le_6195 : 13 ≤ p := le_trans (by norm_num) h_le_1434
  have hP : (100 : ℝ) ≤ p := by
    have : (100 : ℕ) ≤ p := le_trans (by norm_num) h_le_1434
    exact_mod_cast this
  refine torsion_coordinates_global_bound W p T x y hΔ hp (by omega) h_le_562.1 hxy hloc _ ?_
  intro L _ _ _ r hr hx hy hlr
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have key := finite_order_height_estimate (jInv_1 W) y hy0 ((p : ℤ) - 2) (24 * p) 6 p (by norm_num)
    hp.ne_zero (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000)
    (fun w => place_extension_comparison W p h_le_6195 x y L r hr hx hy hlr h1 h2 w)
    (fun v => by
      have := archimedean_root_log_bound p (jInv_1 W) x y hy0 v.embedding (h3 v.embedding) (h4 v.embedding)
      rw [log_max_one_eq_pos_log (norm_nonneg _), InfinitePlace.norm_embedding_eq,
        InfinitePlace.norm_embedding_eq] at this
      push_cast
      exact this)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLP : log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have num := product_error_estimate hP hL hLP
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at key
  have hc : (0 : ℝ) < p - 2 := by linarith
  have : ((p : ℝ) - 2) * Height.logHeight₁ (jInv_1 W) ≤
      ((p : ℝ) - 2) * (log p ^ 21 * finrank ℚ F) := by
    nlinarith
  exact le_of_mul_le_mul_left this hc

end Corollaries_1

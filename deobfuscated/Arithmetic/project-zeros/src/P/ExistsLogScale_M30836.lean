module

public import P.SmoothHomogeneousPresentation_M40442
public import P.FamilyBoundComponent_M59124
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem admissible_scale_of_pow_le {c j : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {T'' : ℝ} (hW : AdmissibleScale c sc g sc.T) (h_loc_10516 : sc.T ≤ T'')
    (ten_101 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) : AdmissibleScale j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hW
  have adj_101 : 0 < T'' := by linarith [sc.hundred_le_thirtieth_power]
  refine ⟨h1.trans h_loc_10516, h2.trans h_loc_10516, ten_101.trans h3, hb.trans h4, hb.trans h5, abv_100, fun P hP => ?_, h_loc_9582⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) ten_101
  gcongr

theorem exists_log_scale (sc : RationalUltrascale) {β : ℝ} (hβ : 1 ≤ β) {C k cH : ℕ}
    (hC : 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 ≤ C) (hY : (β * sc.T) ^ C ≤ sc.Y) (q : ℕ) [NeZero q]
    (h_loc_3603 : Real.log q ≤ sc.T / 4) :
    ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ Q₀ ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ Q₀ ∧ Real.log Q₀ ≤ 2 * sc.T := by
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_lt_228 := RationalUltrascale.rational_ultrascale_bounds sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have h_loc_3706 : Real.log sc.Y ≤ sc.T := by nlinarith [sc.log_bound_eq, h_lt_228.2.1]
  have h_le_2928 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_le_1349 : Real.log 4 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_8835 : Real.log (β * sc.T) = Real.log β + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have homogeneous_pred : (C : ℝ) * Real.log (β * sc.T) ≤ sc.T := by
    have hpos : 0 < (β * sc.T) ^ C := pow_pos (by nlinarith) C
    have h1 : Real.log ((β * sc.T) ^ C) ≤ Real.log sc.Y := Real.log_le_log hpos hY
    rw [Real.log_pow] at h1
    linarith
  have h_le_6593 : 0 ≤ Real.log (β * sc.T) := by rw [h_le_8835]; linarith
  have h_le_7367 : Real.log (4 * sc.T) ≤ 2 * Real.log (β * sc.T) := by
    rw [Real.log_mul (by norm_num) (by positivity), h_le_8835]; linarith
  have h_le_6803 : Real.log (β * (4 * sc.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (β * sc.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have : Real.log β ≤ Real.log (β * sc.T) := by rw [h_le_8835]; linarith
    nlinarith
  have integral_finset : 4 * ((k : ℝ) + 10) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 * (k + 10) ≤ C by omega)) h_le_6593
  have finite_group_eq : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * cH * (2 * k + 3) ≤ C by nlinarith)) h_le_6593
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_mem_1528 : 0 < sc.Y := by linarith [h_lt_228.1]
  have h_le_478 : 1 ≤ (q : ℝ) * (4 * sc.T) ^ (k + 10) :=
    one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms (one_le_pow₀ (by linarith))
  have h_loc_21603 : Real.log ((q : ℝ) * (4 * sc.T) ^ (k + 10)) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have e1 : ((k + 10 : ℕ) : ℝ) = (k : ℝ) + 10 := by push_cast; ring
    rw [e1]
    have h1 : ((k : ℝ) + 10) * Real.log (4 * sc.T) ≤ ((k : ℝ) + 10) * (2 * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_le_7367 (by positivity)
    linarith
  have h_le_1984 : Real.log (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (β * (4 * sc.T) ^ (k + 1)) ≤
        (cH : ℝ) * ((2 * k + 3) * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_le_6803 (Nat.cast_nonneg _)
    have h3 := sc.log_bound_eq
    linarith
  obtain ⟨M, hM1, hM2, h_le_7933, h_le_2254⟩ : ∃ M : ℝ, (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ M ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ M ∧ 1 ≤ M ∧ Real.log M ≤ 3 * sc.T / 2 := by
    rcases le_total ((q : ℝ) * (4 * sc.T) ^ (k + 10)) (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) with h | h
    · exact ⟨_, h, le_rfl, h_le_478.trans h, h_le_1984⟩
    · exact ⟨_, le_rfl, h, h_le_478, h_loc_21603⟩
  have h_lt_460 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  have h_loc_1970 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_loc_22918 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  refine ⟨⌈M⌉₊, ⟨h_lt_460.ne'⟩, hM1.trans h_loc_1970, hM2.trans h_loc_1970, ?_⟩
  have h1 := Real.log_le_log (by positivity) h_loc_22918
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 800000 in
theorem exists_refined_ultrascale (hS : galois_field_measure_condition) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c sc g q₀ l L m a q →
      ∃ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
        SmoothHomogeneousPresentation k (laurent_coefficient_map sc k hG he) g q₀ l L m a q ∧ (4 * sc.T) ^ 10 ≤ sc.G ∧
        ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (laurent_coefficient_map sc k hG he).T ^ 10 ≤ Q₀ ∧
          (q : ℝ) * (laurent_coefficient_map sc k hG he).T ^ k ≤ Q₀ ∧
          Real.log Q₀ ≤ (laurent_coefficient_map sc k hG he).T / 2 ∧ Nonempty (w.InvariantPairApproximation (laurent_coefficient_map sc k hG he) Q₀ a) := by
  obtain ⟨cH, hH⟩ := exists_constant_of_galois_measure hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro w sc g q₀ l L m a q _ h_loc_4613
  obtain ⟨⟨⟨he, h_mem_1684⟩, hW⟩, hG, hq₀, h_loc_12004, h_loc_18130, hL, hm, hst, hle, hon, h_mem_156, hq, h_loc_3603⟩ := h_loc_4613
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_le_2001 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_loc_21255 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have hme_102 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ pol_110 hj
  have h_le_7391 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ h_mem_2083 hj
  have h_loc_5200 : ∀ i j : ℕ, (g.β * (4 * sc.T) ^ j) ^ i ≤ (g.β * sc.T) ^ ((2 * j + 1) * i) := by
    intro i j
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ j ≤ g.β * sc.T ^ (2 * j) := mul_le_mul_of_nonneg_left (h_loc_21255 j) (by linarith)
      _ ≤ g.β ^ (2 * j + 1) * sc.T ^ (2 * j + 1) :=
          mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ (2 * j + 1) := (mul_pow _ _ _).symm
  have polynomial_matrix_identity : 8 * sc.T ≤ sc.G := by
    have h1 := h_le_7391 2 (by omega)
    have h2 : sc.T ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) h_le_2001 2
    nlinarith
  have h_le_7418 : (4 * sc.T) ^ 10 ≤ sc.G :=
    ((h_loc_21255 10).trans (hme_102 _ (by omega))).trans ((pow_le_pow_left₀ (by linarith) h_le_2001 C).trans hG)
  have h_le_2367 : 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T ^ C := by
    calc 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T * sc.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (h_loc_21255 _) (by positivity) (by linarith)
      _ = sc.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ _ := hme_102 _ (by omega)
  have h_lt_1240 : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
    have hpos : 0 < (4 * sc.T) ^ (k + 1) := by positivity
    have h_lt_1150 : 0 < sc.T ^ C := by positivity
    calc 4 * sc.e ≤ 4 * (sc.T ^ C)⁻¹ := by linarith
      _ ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ h_lt_1150, inv_mul_eq_div, le_div_iff₀ hpos]
        exact h_le_2367
  have hb1 : (g.β * (4 * sc.T)) ^ k ≤ (g.β * sc.T) ^ (3 * k) := by
    have := h_loc_5200 k 1
    rw [pow_one] at this
    simpa [show (2 * 1 + 1) * k = 3 * k by ring] using this
  refine ⟨polynomial_matrix_identity, h_lt_1240, ⟨⟨⟨?_, h_mem_1684⟩, ?_⟩, ?_, hq₀, ?_, h_loc_18130, ?_, hm, hst, hle, hon, h_mem_156, ?_, ?_⟩, h_le_7418, ?_⟩
  · show ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ k)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  · show AdmissibleScale k sc g (4 * sc.T)
    exact admissible_scale_of_pow_le hW (by linarith) ((h_loc_21255 k).trans (hme_102 _ (by omega))) (hb1.trans (h_le_7391 _ (by omega)))
  · show (g.β * (4 * sc.T)) ^ k ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
    refine le_max_of_le_right (le_tenth_root_of_pow_le_1 (by positivity) ?_)
    calc ((g.β * (4 * sc.T)) ^ k) ^ 10 ≤ ((g.β * sc.T) ^ (3 * k)) ^ 10 := pow_le_pow_left₀ (by positivity) hb1 10
      _ = (g.β * sc.T) ^ (30 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ C := h_le_7391 _ (by omega)
      _ ≤ sc.G := hG
  · show (q₀ : ℝ) ≤ 4 * sc.T
    linarith
  · show Real.exp (L * g.η) ≤ q₀ * (1 - 1 / (4 * sc.T))
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / (4 * sc.T) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · show (q₀ : ℝ) ^ m * (4 * sc.T) ^ k ≤ q
    exact (mul_le_mul_of_nonneg_left ((h_loc_21255 k).trans (hme_102 _ (by omega))) (by positivity)).trans hq
  · show Real.log q ≤ 4 * sc.T / 4
    linarith
  · obtain ⟨Q₀, _, hQa, hQb, h_le_8335⟩ := exists_log_scale sc hβ (C := C) (k := k) (cH := cH) (by omega)
      (hW.2.2.2.1.trans sc.lower_scale_le_height) q h_loc_3603
    have hA1 : 1 ≤ 4 * sc.T := by linarith
    refine ⟨Q₀, inferInstance, ?_, ?_, ?_, ?_⟩
    · show (q : ℝ) * (4 * sc.T) ^ 10 ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show (q : ℝ) * (4 * sc.T) ^ k ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show Real.log Q₀ ≤ 4 * sc.T / 2
      linarith
    · have h_le_6995 : 4 * sc.T ≤ (4 * sc.T) ^ (k + 1) := le_self_pow₀ hA1 (by omega)
      have ten_101 : ((4 * sc.T) ^ (k + 1)) ^ cH ≤ sc.T ^ C := by
        rw [← pow_mul]; exact (h_loc_21255 _).trans (hme_102 _ (by nlinarith))
      have hb : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH) := h_loc_5200 cH (k + 1)
      have h_mem_1359 : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ C := hb.trans (h_le_7391 _ (by nlinarith))
      have hbG : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := by
        refine le_max_of_le_right (le_tenth_root_of_pow_le_1 (by positivity) ?_)
        calc ((g.β * (4 * sc.T) ^ (k + 1)) ^ cH) ^ 10 ≤ ((g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH)) ^ 10 :=
              pow_le_pow_left₀ (by positivity) hb 10
          _ = (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH * 10) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ C := h_le_7391 _ (by nlinarith)
          _ ≤ sc.G := hG
      have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one (by linarith)]; linarith)
      have hτ : sc.τ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := by
        have adj_101 : 0 < sc.T := by linarith
        have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
        have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
          pow_le_of_le_one (div_nonneg sc.ramification_index_pos.le adj_101.le) (h1.trans he1) (by norm_num)
        have h3 : (sc.T ^ C)⁻¹ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) ten_101
        exact sc.tau_eq_1.trans (h2.trans (h1.trans (he.trans h3)))
      have h_loc_13532 : nonnegative_function_family_bound sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : (Q₀ : ℝ) ≤ Real.exp (4 * sc.T) := by
        rw [← Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀) : (0 : ℝ) < Q₀)]
        exact Real.exp_le_exp.2 (by linarith)
      have h_loc_16275 : AdmissibleScale cH sc g ((4 * sc.T) ^ (k + 1)) :=
        admissible_scale_of_pow_le hW ((by linarith : sc.T ≤ 4 * sc.T).trans h_le_6995) ten_101 h_mem_1359
      exact hH w (laurent_coefficient_map sc k polynomial_matrix_identity h_lt_1240) g ((4 * sc.T) ^ (k + 1)) h_le_6995 le_rfl h_loc_16275 hbG hτ h_mem_1684 a Q₀ h_loc_13532 hon hle hQb parabolic_lie_automorphism_exp_of_nilpotent_ad

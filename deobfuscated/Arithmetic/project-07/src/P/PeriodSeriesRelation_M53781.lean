module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.BinaryValues_1

open MvPolynomial
open scoped Polynomial

namespace MvPolynomialBaseChange_1

theorem real_cast_val_eq_aeval_1 (f : BinaryPolynomial_1) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : BinaryPolynomial_1) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem eval_slice_discriminant (f : BinaryPolynomial_1) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem derivative_slice (f : BinaryPolynomial_1) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem iterate_derivative_slice (f : BinaryPolynomial_1) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_slice, ih]

theorem card_int_interval_le (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem card_le_of_vertical_fiber_bound (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have first_period_eq : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have hlo_133 : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have h_loc_2541 : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine card_int_interval_le _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ hlo_133
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right h_loc_2541 first_period_eq

theorem abs_error_iff_interval {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem rpow_le_of_growth_bounds (v C K e ε m F G : ℝ) (k : ℕ) (wed_100 : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (hei_109 : e * v ^ m ≤ G) (height_linear_forms_le : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have height_cons_one_le_sum : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos height_cons_one_le_sum _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK height_cons_one_le_sum.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast height_cons_one_le_sum.le, Real.rpow_add height_cons_one_le_sum, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add height_cons_one_le_sum]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := hei_109.trans (height_linear_forms_le.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem height_le_of_sum_bounds (l μ ρ e BoundedProjectionData C1 h_loc_20139 B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ BoundedProjectionData) (integral_finset : 0 < C1)
    (hKu : 0 ≤ h_loc_20139) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ h_loc_20139 * B ^ l * (B + 1))
    (h2 : card ≤ h_loc_20139 * B ^ l * (BoundedProjectionData * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * h_loc_20139 + h_loc_20139 * BoundedProjectionData * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have h_le_3296 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_505 : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have lie_103 : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have h_loc_1758 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg lie_103.le _
  have h_loc_5694 : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have h_le_8029 : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg integral_finset.le _
  have lie_bracket_eq_zero_of_ne : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have h_mem_588 : 0 ≤ h_loc_20139 * BoundedProjectionData * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases h_mem_2233 : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) h_mem_2233 (by positivity)
    have spe_100 : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ h_loc_20139 * B ^ l * (B + 1) := h1
      _ = h_loc_20139 * (B ^ l * (B + 1)) := by ring
      _ ≤ h_loc_20139 * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left spe_100 hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at h_mem_2233
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ h_lt_505.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow integral_finset.le lie_103.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' h_le_8029
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have h_ne_zero_1056 : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ matrix_comparison_of_local_data]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow lie_103.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have h_le_5447 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow lie_103.le h_mem_2233.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos lie_103 _) h_le_5447 h_ne_zero_1056
      have lift_compatibility_of_intertwining : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul lie_103.le, ← Real.rpow_add lie_103, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ lie_bracket_eq_zero_of_ne
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg lie_103.le _)
        _ = _ := lift_compatibility_of_intertwining
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ h_loc_20139 * B ^ l * (BoundedProjectionData * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = h_loc_20139 * BoundedProjectionData * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ h_loc_20139 * BoundedProjectionData * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem prime_parameter_growth_bound (f : BinaryPolynomial_1) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (level_ne_one : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_loc_9485 : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (hei_109 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region lam a κ c)
    (height_linear_forms_le : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * hom_100 z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [rational_approximation_region, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨coordinate_height_bound_one, hz2⟩ := hz
  have wed_100 : 1 ≤ (z.2 : ℝ) := by linarith
  have height_cons_one_le_sum : 0 < (z.2 : ℝ) := by linarith
  have h_ne_zero_17 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le wed_100 level_ne_one
  have h_ne_zero_12 : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos height_cons_one_le_sum _
  obtain ⟨hu1, hu2⟩ := abs_error_iff_interval.1 coordinate_height_bound_one
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) h_ne_zero_12) hu1
  have h_loc_20439 : 0 ≤ hom_100 z := by unfold hom_100; positivity
  have log_height_le_of_size_bound : hom_100 z ≤ (2 + a + κ) * z.2 := by
    unfold hom_100
    rw [abs_of_pos hu0, abs_of_pos height_cons_one_le_sum]
    nlinarith
  refine rpow_le_of_growth_bounds (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k wed_100 (by linarith) he
    (hei_109 _ _ coordinate_height_bound_one hz2) ?_
  rw [← real_cast_val_eq_aeval_1]
  refine height_linear_forms_le.trans ?_
  have analytic_geometry : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos height_cons_one_le_sum]; linarith
  have h3 : hom_100 z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow h_loc_20439 log_height_le_of_size_bound hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg analytic_geometry h4) k
  gcongr


theorem fiber_weight_sum (f : BinaryPolynomial_1) (lam μ : ℚ) (a κ c e BoundedProjectionData B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (h_loc_9485 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (h_le_7841 : (k : ℝ) < μ)
    (hei_109 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ BoundedProjectionData * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ BoundedProjectionData * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | eva_108
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' eva_108) (V.max' eva_108) _ N V hL hN ?_ ?_
    · intro t ht
      rw [iterate_derivative_slice, eval_slice_discriminant]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨h_loc_22601, h_loc_19827, h_arg_10608, -⟩ := hV _ (V.min'_mem eva_108)
      obtain ⟨h_le_3456, -, -, -⟩ := hV _ (V.max'_mem eva_108)
      have h_loc_9423 : B ≤ t := le_trans h_arg_10608 h1
      have exc_101 : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' eva_108 : ℝ) := by linarith
      have h_loc_5768 : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [abs_error_iff_interval] at h_loc_22601 h_le_3456 ⊢
        have m1 : ((V.min' eva_108 : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have dot_product_singleton_words : t ^ (lam : ℝ) ≤ ((V.max' eva_108 : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow exc_101.le h2 hl.le
        have ad_cube_apply_eq_ad_apply := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have number_field_polynomial_data_2 := mul_le_mul_of_nonneg_left dot_product_singleton_words (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [h_loc_22601.2, h_le_3456.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := hei_109 _ _ h_loc_5768 (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [eval_slice_discriminant]
      exact (hV n hn).2.2.2


theorem period_series_relation (f : BinaryPolynomial_1) (lam μ : ℚ) (a κ c e BoundedProjectionData B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (level_ne_one : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_loc_9485 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (h_le_7841 : (k : ℝ) < μ)
    (hei_109 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ BoundedProjectionData * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (BoundedProjectionData * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have h_loc_5694 : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have h_loc_3173 : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) level_ne_one
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := abs_error_iff_interval.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left (p2.trans h_loc_3173) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := card_int_interval_le ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      BoundedProjectionData * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine fiber_weight_sum f lam μ a κ c e BoundedProjectionData B N k u hl hκ h_loc_9485 he hB hN h_le_7841 hei_109 hCs _ ?_
    intro v wed_100
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 wed_100
    obtain ⟨h_loc_16434, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z h_loc_16434
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have h_loc_21332 := card_le_of_vertical_fiber_bound T _ _ _ hxy hu hM1
  have h_le_3343 := card_le_of_vertical_fiber_bound T _ _ _ hxy hu hM2
  constructor
  · exact h_loc_21332.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact h_le_3343.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end MvPolynomialBaseChange_1

open MvPolynomialBaseChange_1 in
theorem submodule_condition_holds : submodule_condition := by
  intro h_le_3895 hlo_117 hSub differential_condition f lam μ a hTop homogeneous_pred h_le_5226 ha hk hμ
  obtain ⟨κ, c, e, hκ, h_loc_9485, hc, he, hT⟩ := differential_condition f lam μ a hTop homogeneous_pred ha
  set k := encard_ge_of_short_vector f lam μ a with h_arg_1200
  have matrix_comparison_of_local_data : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast homogeneous_pred
  have level_ne_one : (lam : ℝ) ≤ 1 := by exact_mod_cast h_le_5226
  have h_ne_zero_748 : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have h_le_3296 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_878 : κ < a := by linarith
  have h_le_7841 : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with h_arg_3884
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, h_loc_21797⟩ := h_le_3895 f ε hε
  obtain ⟨BoundedProjectionData, hCs⟩ := hSub k matrix_comparison_of_local_data
  have h_le_5865 : 0 ≤ BoundedProjectionData := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with h_loc_19799
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [h_arg_3884]
      field_simp
    rw [h_loc_19799, this]
    linarith
  have h_lt_505 : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with h_arg_10041
  have integral_finset : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have h_le_2133 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz h_loc_9833
    have height_linear_forms_le := h_loc_21797 z h_loc_9833 k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at height_linear_forms_le
    exact prime_parameter_growth_bound f lam μ a κ c e C ε k level_ne_one hκ h_lt_878 hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz height_linear_forms_le
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with h_arg_13908
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one h_lt_505]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set h_loc_20139 : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * h_loc_20139 + h_loc_20139 * BoundedProjectionData * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine hlo_117 f H (rational_approximation_region lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [rational_approximation_region, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz h_loc_9833
    have h1 := h_le_2133 z hz h_loc_9833
    simp only [rational_approximation_region, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have height_cons_one_le_sum : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul height_cons_one_le_sum.le, mul_one_div_cancel h_lt_505.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg height_cons_one_le_sum.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow integral_finset.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have h_loc_20465 := period_series_relation f lam μ a κ c e BoundedProjectionData B N k hl level_ne_one hκ h_lt_878 he hB (by linarith) h_le_7841
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨h_mem_158, -, h_le_7404, h_arg_1042, h_arg_10748⟩ := hTm z hz
        simp only [rational_approximation_region, Set.mem_ofPred_eq, Rat.cast_intCast] at h_mem_158
        rw [real_cast_val_eq_aeval_1] at h_le_7404
        exact ⟨h_mem_158.1, h_mem_158.2, h_arg_1042, h_arg_10748, h_le_7404⟩)
    have h_loc_1758 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with h_loc_17865 | ⟨z, hz⟩
    · rw [h_loc_17865, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg integral_finset.le _)) h_loc_1758
    · obtain ⟨h_mem_158, h_mem_2001, h_le_7404, h_loc_14058, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) h_loc_14058 h_lt_505.le
          _ ≤ C1 * |(val f z : ℝ)| := h_le_2133 z h_mem_158 h_mem_2001
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left h_le_7404 integral_finset.le
      have := height_le_of_sum_bounds lam μ ρ e BoundedProjectionData C1 h_loc_20139 B N T.card k matrix_comparison_of_local_data hl h_ne_zero_748 hρ he h_le_5865 integral_finset
        (by linarith) hB hN hBN h_loc_20465.1 h_loc_20465.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_loc_1758)

end w_arith.Deduction_1.BinaryValues_1

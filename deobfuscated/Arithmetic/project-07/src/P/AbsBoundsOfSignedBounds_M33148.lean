module
public import P.CoordinateConstantNonneg_M65009

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace MultivariatePolynomial_1
open MvPolynomial

theorem affine_separation_lower_bound {a a' b' κ B u v d : ℝ} (h_arg_11332 : |a' - a| = d) (hd : 0 < d)
    (h_loc_24204 : κ ≤ d / 4) (hB0 : 0 < B) (hB : 4 * |b'| / d ≤ B) (wed_100 : B ≤ v) (polynomial_span_condition_holds : v ≤ 2 * B)
    (hu : |u - a * v| ≤ κ * v) :
    d * B / 2 ≤ |u - a' * v - b'| ∧ |u - a' * v - b'| ≤ 3 * d * B ∧
      0 < (u - a' * v - b') * (a - a') := by
  have hB' : 4 * |b'| ≤ B * d := (div_le_iff₀ hd).1 hB
  have height_cons_one_le_sum : 0 < v := hB0.trans_le wed_100
  have h_loc_15533 : κ * v ≤ d * v / 4 := by nlinarith
  have h_loc_8309 : |b'| ≤ d * v / 4 := by nlinarith
  have hr : |(u - a' * v - b') - (a - a') * v| ≤ d * v / 2 := by
    have h1 : (u - a' * v - b') - (a - a') * v = (u - a * v) - b' := by ring
    rw [h1]
    have := abs_sub (u - a * v) b'
    linarith
  have hx : |(a - a') * v| = d * v := by rw [abs_mul, abs_sub_comm, h_arg_11332, abs_of_pos height_cons_one_le_sum]
  have hei_109 : d * v / 2 ≤ |u - a' * v - b'| := by
    have h2 : (a - a') * v = (u - a' * v - b') - ((u - a' * v - b') - (a - a') * v) := by ring
    have := abs_sub (u - a' * v - b') ((u - a' * v - b') - (a - a') * v)
    rw [← h2, hx] at this
    linarith
  have height_linear_forms_le : |u - a' * v - b'| ≤ 3 * d * B := by
    have h2 : u - a' * v - b' = ((u - a' * v - b') - (a - a') * v) + (a - a') * v := by ring
    have := abs_add_le ((u - a' * v - b') - (a - a') * v) ((a - a') * v)
    rw [← h2, hx] at this
    nlinarith
  refine ⟨by nlinarith, height_linear_forms_le, ?_⟩
  have hxr : -(d * |(u - a' * v - b') - (a - a') * v|) ≤
      (a - a') * ((u - a' * v - b') - (a - a') * v) := by
    have := neg_abs_le ((a - a') * ((u - a' * v - b') - (a - a') * v))
    rwa [abs_mul, abs_sub_comm a a', h_arg_11332] at this
  have hsq : (a - a') * (a - a') = d * d := by
    rw [← h_arg_11332, abs_mul_abs_self]
    ring
  have h3 : (u - a' * v - b') * (a - a') =
      (a - a') * (a - a') * v + (a - a') * ((u - a' * v - b') - (a - a') * v) := by ring
  rw [h3, hsq]
  nlinarith [mul_le_mul_of_nonneg_left hr hd.le, mul_pos (mul_pos hd hd) height_cons_one_le_sum]

theorem abs_bounds_of_signed_bounds {σ ς s : ℝ} (hσ : 0 < σ) (h_arg_11528 : ς = 1 ∨ ς = -1) (h1 : σ ≤ ς * s)
    (h2 : ς * s ≤ 2 * σ) : σ ≤ |s| ∧ |s| ≤ 2 * σ := by
  rcases h_arg_11528 with rfl | rfl
  · rw [one_mul] at h1 h2
    rw [abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul] at h1 h2
    rw [abs_of_neg (by linarith)]
    exact ⟨h1, h2⟩

theorem mul_pos_of_common_sign {σ ς s s' : ℝ} (hσ : 0 < σ) (h_arg_11528 : ς = 1 ∨ ς = -1) (h : σ ≤ ς * s)
    (h' : σ ≤ ς * s') : 0 < s * s' := by
  rcases h_arg_11528 with rfl | rfl <;> nlinarith

theorem mul_pos_of_common_factor {x t t' : ℝ} (h : 0 < t * x) (h' : 0 < t' * x) : 0 < t * t' := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos h h', mul_self_nonneg x, mul_nonpos_iff.2 (Or.inr ⟨hc, mul_self_nonneg x⟩)]

theorem strip_parameter_estimate {y B σ K Γ Cb BoundedProjectionData CompatibleRealComplexCoordinates d e l w : ℝ} (hy : 1 ≤ y) (hB : 0 < B) (hσ : 0 < σ)
    (hK : 1 ≤ K) (hΓ : 0 ≤ Γ) (h_le_1880 : Γ ≤ K) (h_loc_3918 : 0 ≤ Cb) (hCs : 0 ≤ BoundedProjectionData) (projective_scalar_extension : 0 ≤ CompatibleRealComplexCoordinates)
    (hd : 0 < d) (he : 0 < e) (h_ne_zero_707 : K * y ^ 32 ≤ σ * B) (h_le_3404 : σ * B ≤ BoundedProjectionData * y ^ 49)
    (h_iff_5 : σ ≤ B) (hl : l = B / y ^ 25) (hw : w = Cb * (Γ * y ^ 49 / (σ * B ^ 2) + l * σ / B)) :
    (2 * B / e / l + 1) * (CompatibleRealComplexCoordinates * (1 + max 1 ((l + w) / d) * (w + w))) ≤
      (2 / e + 1) * (CompatibleRealComplexCoordinates * (1 + (2 * (Cb * (1 + BoundedProjectionData)) +
        2 * (Cb * (1 + BoundedProjectionData) + (Cb * (1 + BoundedProjectionData)) ^ 2) / d))) * y ^ 41 := by
  have hy0 : 0 < y := by linarith
  have h_loc_21860 := hy0.ne'
  have h_exists_12 := hB.ne'
  have h_ne_zero_1276 := hd.ne'
  have h_loc_23496 := he.ne'
  obtain ⟨C₁, hC₁⟩ : ∃ c, c = Cb * (1 + BoundedProjectionData) := ⟨_, rfl⟩
  rw [← hC₁]
  have h_le_1863 : 0 ≤ C₁ := hC₁ ▸ mul_nonneg h_loc_3918 (by linarith)
  have hlo_200 : 0 < l := hl ▸ div_pos hB (pow_pos hy0 25)
  have hle_127 : l * y ^ 25 = B := by rw [hl]; field_simp
  have h_loc_8880 : y ^ 16 ≤ B := by
    have h1 : (y ^ 16) ^ 2 ≤ B ^ 2 := by
      calc (y ^ 16) ^ 2 = 1 * y ^ 32 := by ring
        _ ≤ K * y ^ 32 := mul_le_mul_of_nonneg_right hK (pow_pos hy0 32).le
        _ ≤ σ * B := h_ne_zero_707
        _ ≤ B * B := mul_le_mul_of_nonneg_right h_iff_5 hB.le
        _ = B ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (pow_pos hy0 16).le hB.le two_ne_zero).1 h1
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg h_loc_3918 (add_nonneg
      (div_nonneg (mul_nonneg hΓ (pow_pos hy0 49).le) (mul_pos hσ (pow_pos hB 2)).le)
      (div_nonneg (mul_nonneg hlo_200.le hσ.le) hB.le))
  have a1 : Γ * y ^ 49 / (σ * B ^ 2) ≤ y ^ 24 / B := by
    rw [div_le_div_iff₀ (mul_pos hσ (pow_pos hB 2)) hB]
    calc Γ * y ^ 49 * B = (Γ * y ^ 32) * (y ^ 17 * B) := by ring
      _ ≤ (K * y ^ 32) * (y ^ 17 * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_1880 (pow_pos hy0 32).le)
            (mul_pos (pow_pos hy0 17) hB).le
      _ ≤ (σ * B) * (y ^ 24 * B) :=
          mul_le_mul h_ne_zero_707 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by norm_num)) hB.le)
            (mul_pos (pow_pos hy0 17) hB).le (mul_pos hσ hB).le
      _ = y ^ 24 * (σ * B ^ 2) := by ring
  have a2 : l * σ / B ≤ BoundedProjectionData * y ^ 24 / B := by
    apply div_le_div_of_nonneg_right _ hB.le
    have h1 : l * σ * y ^ 25 ≤ BoundedProjectionData * y ^ 24 * y ^ 25 := by
      calc l * σ * y ^ 25 = σ * (l * y ^ 25) := by ring
        _ = σ * B := by rw [hle_127]
        _ ≤ BoundedProjectionData * y ^ 49 := h_le_3404
        _ = BoundedProjectionData * y ^ 24 * y ^ 25 := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hy0 25)
  obtain ⟨h, hh⟩ : ∃ c, c = y ^ 24 / B := ⟨_, rfl⟩
  have h_loc_7383 : w ≤ C₁ * h := by
    rw [hw, hh, hC₁]
    calc Cb * (Γ * y ^ 49 / (σ * B ^ 2) + l * σ / B) ≤ Cb * (y ^ 24 / B + BoundedProjectionData * y ^ 24 / B) :=
          mul_le_mul_of_nonneg_left (add_le_add a1 a2) h_loc_3918
      _ = Cb * (1 + BoundedProjectionData) * (y ^ 24 / B) := by ring
  have h_le_4607 : h ≤ y ^ 8 := by
    rw [hh, div_le_iff₀ hB]
    calc y ^ 24 = y ^ 8 * y ^ 16 := by ring
      _ ≤ y ^ 8 * B := mul_le_mul_of_nonneg_left h_loc_8880 (pow_pos hy0 8).le
  have hlh : l * h ≤ 1 := by
    have h1 : l * h * y = 1 := by rw [hl, hh]; field_simp
    nlinarith
  have h_le_2207 : 1 ≤ y ^ 16 := one_le_pow₀ hy
  have h_loc_16076 : y ^ 8 ≤ y ^ 16 := pow_le_pow_right₀ hy (by norm_num)
  have h_loc_14296 : w ≤ C₁ * y ^ 16 :=
    h_loc_7383.trans ((mul_le_mul_of_nonneg_left h_le_4607 h_le_1863).trans (mul_le_mul_of_nonneg_left h_loc_16076 h_le_1863))
  have h_loc_20566 : l * w ≤ C₁ * y ^ 16 := by
    calc l * w ≤ l * (C₁ * h) := mul_le_mul_of_nonneg_left h_loc_7383 hlo_200.le
      _ = C₁ * (l * h) := by ring
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hlh h_le_1863
      _ ≤ C₁ * y ^ 16 := mul_le_mul_of_nonneg_left h_le_2207 h_le_1863
  have hww : w ^ 2 ≤ C₁ ^ 2 * y ^ 16 := by
    calc w ^ 2 ≤ (C₁ * y ^ 8) ^ 2 :=
          pow_le_pow_left₀ hw0 (h_loc_7383.trans (mul_le_mul_of_nonneg_left h_le_4607 h_le_1863)) 2
      _ = C₁ ^ 2 * y ^ 16 := by ring
  have hM : max 1 ((l + w) / d) * (w + w) ≤ (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d) * y ^ 16 := by
    have hq : 0 ≤ (l + w) / d := div_nonneg (by linarith) hd.le
    have hmax : max 1 ((l + w) / d) ≤ 1 + (l + w) / d := max_le (by linarith) (by linarith)
    have h2 : 2 * (l * w + w ^ 2) ≤ 2 * ((C₁ + C₁ ^ 2) * y ^ 16) := by nlinarith
    calc max 1 ((l + w) / d) * (w + w) ≤ (1 + (l + w) / d) * (w + w) :=
          mul_le_mul_of_nonneg_right hmax (by linarith)
      _ = 2 * w + 2 * (l * w + w ^ 2) / d := by field_simp; ring
      _ ≤ 2 * (C₁ * y ^ 16) + 2 * ((C₁ + C₁ ^ 2) * y ^ 16) / d :=
          add_le_add (by linarith) (div_le_div_of_nonneg_right h2 hd.le)
      _ = (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d) * y ^ 16 := by ring
  have first_period_eq : 0 ≤ max 1 ((l + w) / d) * (w + w) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by linarith)
  have hL : 2 * B / e / l + 1 ≤ (2 / e + 1) * y ^ 25 := by
    have h1 : 2 * B / e / l = 2 / e * y ^ 25 := by rw [← hle_127]; field_simp
    have h2 : 1 ≤ y ^ 25 := one_le_pow₀ hy
    rw [h1]
    calc 2 / e * y ^ 25 + 1 ≤ 2 / e * y ^ 25 + y ^ 25 := by linarith
      _ = (2 / e + 1) * y ^ 25 := by ring
  have hE : 0 ≤ (2 / e + 1) * y ^ 25 :=
    mul_nonneg (by have := div_pos two_pos he; linarith) (pow_pos hy0 25).le
  calc (2 * B / e / l + 1) * (CompatibleRealComplexCoordinates * (1 + max 1 ((l + w) / d) * (w + w)))
      ≤ ((2 / e + 1) * y ^ 25) * (CompatibleRealComplexCoordinates * ((1 + (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d)) * y ^ 16)) := by
        refine mul_le_mul hL (mul_le_mul_of_nonneg_left ?_ projective_scalar_extension) (mul_nonneg projective_scalar_extension (by linarith)) hE
        nlinarith
    _ = (2 / e + 1) * (CompatibleRealComplexCoordinates * (1 + (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d))) * y ^ 41 := by ring

theorem polynomial_strip_bound (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ BoundedProjectionData Γ CompatibleRealComplexCoordinates : ℝ) (hk : 2 ≤ k)
    (eventually_det_norm_controls_sum : a' ≠ a) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (h_loc_24204 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (height_bound_scaled_monomial : coordinate_gap_bound_of_derivative_bound)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ CompatibleRealComplexCoordinates * (1 + l * (w + w))) :
    ∃ K B₀ C : ℝ, 0 < K ∧ ∀ (y B σ ς : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → B₀ ≤ B → 1 ≤ B →
      K * y ^ 32 / B ≤ σ → (ς = 1 ∨ ς = -1) →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ BoundedProjectionData * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49 ∧
        σ ≤ ς * ((z.1 : ℝ) - a * z.2 - b) ∧ ς * ((z.1 : ℝ) - a * z.2 - b) ≤ 2 * σ) →
      (T.card : ℝ) ≤ C * y ^ 41 := by
  obtain ⟨d, h_arg_11332⟩ : ∃ c, |a' - a| = c := ⟨_, rfl⟩
  have hd : 0 < d := h_arg_11332 ▸ abs_pos.mpr (sub_ne_zero.mpr eventually_det_norm_controls_sum)
  rw [h_arg_11332] at h_loc_24204
  obtain ⟨e, h_arg_13085⟩ : ∃ c, c = min (d / 2) (1 / (3 * d)) := ⟨_, rfl⟩
  have he : 0 < e := h_arg_13085 ▸ lt_min (by positivity) (by positivity)
  have he1 : e ≤ d / 2 := h_arg_13085 ▸ min_le_left _ _
  have intertwine_transformed_operator : e * (3 * d) ≤ 1 := by
    have h1 : e ≤ 1 / (3 * d) := h_arg_13085 ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨Cb, h_le_1074, h_loc_3918⟩ := height_bound_scaled_monomial F k e hk he hsupp htop
  have h_le_4188 : 0 ≤ Cb := by linarith
  have projective_scalar_extension : 0 ≤ CompatibleRealComplexCoordinates := by
    have h1 := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
    simpa using h1
  have h_le_6979 : 0 ≤ max Γ 0 := le_max_right _ _
  have h_le_5865 : 0 ≤ max BoundedProjectionData 0 := le_max_right _ _
  have hC₁ : 0 ≤ Cb * (1 + max BoundedProjectionData 0) := mul_nonneg h_le_4188 (by linarith)
  have hC : 0 ≤ (2 / e + 1) * (CompatibleRealComplexCoordinates * (1 + (2 * (Cb * (1 + max BoundedProjectionData 0)) +
      2 * (Cb * (1 + max BoundedProjectionData 0) + (Cb * (1 + max BoundedProjectionData 0)) ^ 2) / d))) := by
    refine mul_nonneg (by have := div_pos two_pos he; linarith) (mul_nonneg projective_scalar_extension ?_)
    have : 0 ≤ 2 * (Cb * (1 + max BoundedProjectionData 0) + (Cb * (1 + max BoundedProjectionData 0)) ^ 2) / d := by positivity
    linarith
  refine ⟨max 1 (max Cb Γ), max Cb (max (2 * |b|) (4 * |b'| / d)),
    (2 / e + 1) * (CompatibleRealComplexCoordinates * (1 + (2 * (Cb * (1 + max BoundedProjectionData 0)) +
      2 * (Cb * (1 + max BoundedProjectionData 0) + (Cb * (1 + max BoundedProjectionData 0)) ^ 2) / d))),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro y B σ ς T hy hB hB1 hσ h_arg_11528 hT
  have hy0 : 0 < y := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hC (pow_pos hy0 41).le
  have hB0 : 0 < B := by linarith
  have hK1 : 1 ≤ max 1 (max Cb Γ) := le_max_left _ _
  have h_le_6190 : Cb ≤ max 1 (max Cb Γ) := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_1880 : max Γ 0 ≤ max 1 (max Cb Γ) :=
    max_le ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)
  have h_ne_zero_707 : max 1 (max Cb Γ) * y ^ 32 ≤ σ * B := (div_le_iff₀ hB0).1 hσ
  have h_le_6533 : 0 < σ := lt_of_lt_of_le (div_pos (mul_pos (by linarith) (pow_pos hy0 32)) hB0) hσ
  have h_le_7567 : Cb ≤ B := (le_max_left _ _).trans hB
  have h_le_1937 : 2 * |b| ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have h_mem_2402 : 4 * |b'| / d ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have h_le_2272 : Cb ≤ σ * B :=
    h_le_6190.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ hy)).trans h_ne_zero_707)
  obtain ⟨hv1, polynomial_span_condition_holds, hu, intermediate_field_valuation_condition_holds_3, -, hs1, det_eq_weight_two_minor⟩ := hT z₀ hz₀
  obtain ⟨exists_bounded_automorphy_factor_1, finite_family_of_valuation_bound⟩ := abs_bounds_of_signed_bounds h_le_6533 h_arg_11528 hs1 det_eq_weight_two_minor
  have h_iff_5 : σ ≤ B := by
    have h1 := abs_sub ((z₀.1 : ℝ) - a * z₀.2) b
    rw [sub_sub] at h1
    have h2 : κ * z₀.2 ≤ B / 2 := by
      calc κ * z₀.2 ≤ 1 / 4 * z₀.2 := mul_le_mul_of_nonneg_right hκ₁ (by linarith)
        _ ≤ B / 2 := by linarith
    rw [sub_sub] at exists_bounded_automorphy_factor_1
    linarith
  have h_le_3404 : σ * B ≤ max BoundedProjectionData 0 * y ^ 49 := by
    calc σ * B ≤ |(z₀.1 : ℝ) - a * z₀.2 - b| * z₀.2 :=
          mul_le_mul exists_bounded_automorphy_factor_1 hv1 hB0.le (abs_nonneg _)
      _ ≤ BoundedProjectionData * y ^ 49 := intermediate_field_valuation_condition_holds_3
      _ ≤ max BoundedProjectionData 0 * y ^ 49 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hy0 49).le
  have hG : max Γ 0 * B ^ (k - 2) * y ^ 49 ≤ σ ^ 2 * B ^ k := by
    have hk' : B ^ k = B ^ (k - 2) * B ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h1 : max Γ 0 * y ^ 49 ≤ (max 1 (max Cb Γ) * y ^ 32) ^ 2 := by
      calc max Γ 0 * y ^ 49 ≤ (max 1 (max Cb Γ) * max 1 (max Cb Γ)) * y ^ 64 :=
            mul_le_mul (h_le_1880.trans (le_mul_of_one_le_right (by linarith) hK1))
              (pow_le_pow_right₀ hy (by norm_num)) (pow_pos hy0 49).le
              (mul_self_nonneg _)
        _ = (max 1 (max Cb Γ) * y ^ 32) ^ 2 := by ring
    rw [hk']
    calc max Γ 0 * B ^ (k - 2) * y ^ 49 = (max Γ 0 * y ^ 49) * B ^ (k - 2) := by ring
      _ ≤ (max 1 (max Cb Γ) * y ^ 32) ^ 2 * B ^ (k - 2) :=
          mul_le_mul_of_nonneg_right h1 (pow_pos hB0 _).le
      _ ≤ (σ * B) ^ 2 * B ^ (k - 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h_ne_zero_707 2) (pow_pos hB0 _).le
      _ = σ ^ 2 * (B ^ (k - 2) * B ^ 2) := by ring
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ T, (σ ≤ |(z.1 : ℝ) - a * z.2 - b| ∧ |(z.1 : ℝ) - a * z.2 - b| ≤ 2 * σ ∧
      e * B ≤ |(z.1 : ℝ) - a' * z.2 - b'| ∧ e * |(z.1 : ℝ) - a' * z.2 - b'| ≤ B ∧
      |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
        max Γ 0 * B ^ (k - 2) * y ^ 49) ∧ 0 < ((z.1 : ℝ) - a' * z.2 - b') * (a - a') ∧
      σ ≤ ς * ((z.1 : ℝ) - a * z.2 - b) := by
    intro z hz
    obtain ⟨hv1, polynomial_span_condition_holds, hu, -, has_deriv_at_radial_eval, hs1, det_eq_weight_two_minor⟩ := hT z hz
    obtain ⟨core_of_structural_hypotheses, htu, polynomial_criterion_of_level_bounds⟩ := affine_separation_lower_bound h_arg_11332 hd h_loc_24204 hB0 h_mem_2402 hv1 polynomial_span_condition_holds hu
    refine ⟨⟨(abs_bounds_of_signed_bounds h_le_6533 h_arg_11528 hs1 det_eq_weight_two_minor).1, (abs_bounds_of_signed_bounds h_le_6533 h_arg_11528 hs1 det_eq_weight_two_minor).2,
      (mul_le_mul_of_nonneg_right he1 hB0.le).trans (by rw [div_mul_eq_mul_div]; exact core_of_structural_hypotheses),
      ?_, ?_⟩,
      polynomial_criterion_of_level_bounds, hs1⟩
    · calc e * |(z.1 : ℝ) - a' * z.2 - b'| ≤ e * (3 * d * B) := mul_le_mul_of_nonneg_left htu he.le
        _ = e * (3 * d) * B := by ring
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right intertwine_transformed_operator hB0.le
        _ = B := one_mul B
    refine has_deriv_at_radial_eval.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hy0 49).le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hB0 _).le
  have ht : ∀ z ∈ T, -(B / e) ≤ (z.1 : ℝ) - a' * z.2 - b' ∧
      (z.1 : ℝ) - a' * z.2 - b' ≤ -(B / e) + 2 * B / e := by
    intro z hz
    have h1 : |(z.1 : ℝ) - a' * z.2 - b'| ≤ B / e := by
      rw [le_div_iff₀ he, mul_comm]
      exact (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).1.2.2.2.1
    have h2 : -(B / e) + 2 * B / e = B / e := by ring
    rw [h2]
    exact abs_le.1 h1
  have hw0 : 0 ≤ Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B) :=
    mul_nonneg h_le_4188 (add_nonneg
      (div_nonneg (mul_nonneg h_le_6979 (pow_pos hy0 49).le) (mul_pos h_le_6533 (pow_pos hB0 2)).le)
      (div_nonneg (mul_nonneg (div_pos hB0 (pow_pos hy0 25)).le h_le_6533.le) hB0.le))
  have hs : ∀ z ∈ T, ∀ z' ∈ T,
      |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ B / y ^ 25 →
        |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤
          Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B) := by
    intro z hz z' hz' h_loc_20426
    obtain ⟨hp, htp, commuting_matrix_polynomial_relation⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z hz
    obtain ⟨hp', h_arg_3020, h_loc_15016⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z' hz'
    have key : |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤
        Cb * (max Γ 0 * B ^ (k - 2) * y ^ 49 / (σ * B ^ k) +
          |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| * σ / B) :=
      h_loc_3918 B σ (max Γ 0 * B ^ (k - 2) * y ^ 49)
        ![(z.1 : ℝ) - a * z.2 - b, (z'.1 : ℝ) - a * z'.2 - b]
        ![(z.1 : ℝ) - a' * z.2 - b', (z'.1 : ℝ) - a' * z'.2 - b'] h_le_7567 h_le_2272 h_iff_5 hG
        (mul_pos_of_common_sign h_le_6533 h_arg_11528 commuting_matrix_polynomial_relation h_loc_15016) (mul_pos_of_common_factor htp h_arg_3020)
        (Fin.forall_fin_two.2 ⟨hp, hp'⟩)
    have h_le_3745 : B ^ (k - 2) ≠ 0 := pow_ne_zero _ hB0.ne'
    have h1 : max Γ 0 * B ^ (k - 2) * y ^ 49 / (σ * B ^ k) = max Γ 0 * y ^ 49 / (σ * B ^ 2) := by
      rw [show B ^ k = B ^ (k - 2) * B ^ 2 by rw [← pow_add, Nat.sub_add_cancel hk],
        show max Γ 0 * B ^ (k - 2) * y ^ 49 = B ^ (k - 2) * (max Γ 0 * y ^ 49) by ring,
        show σ * (B ^ (k - 2) * B ^ 2) = B ^ (k - 2) * (σ * B ^ 2) by ring,
        mul_div_mul_left _ _ h_le_3745]
    rw [h1] at key
    refine key.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h_le_4188)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_20426 h_le_6533.le) hB0.le
  have h_mem_156 := lattice_strip_bound a a' b b' CompatibleRealComplexCoordinates eventually_det_norm_controls_sum hR T (-(B / e)) (2 * B / e) (B / y ^ 25)
    (Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B)) (div_pos hB0 (pow_pos hy0 25))
    hw0 (div_nonneg (by linarith) he.le) ht hs
  rw [h_arg_11332] at h_mem_156
  exact h_mem_156.trans (strip_parameter_estimate hy hB0 h_le_6533 hK1 h_le_6979 h_le_1880 h_le_4188 h_le_5865 projective_scalar_extension hd he h_ne_zero_707 h_le_3404 h_iff_5
    rfl rfl)

end MultivariatePolynomial_1
end w_arith.Deduction_1.BinaryValues_1

module
public import P.AevalTernarySpecialization_M97019
public import P.LeOfQuarticBound_M57459

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace PolynomialGrowth_1

theorem cast_eval_eq_eval_map (G : BinaryPolynomial_1) (x y : ℚ) :
    ((eval ![x, y] G : ℚ) : ℝ) = aeval ![(x : ℝ), (y : ℝ)] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem real_cast_val_eq_aeval (G : BinaryPolynomial_1) (z : ℤ × ℤ) : ((val G z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] G := by
  rw [val, ev, cast_eval_eq_eval_map]
  simp

theorem derivative_lower_bound_implies_expansion (P : Polynomial ℝ) (x y L : ℝ)
    (hL : ∀ t, min x y ≤ t → t ≤ max x y → L ≤ |P.derivative.eval t|) :
    L * |x - y| ≤ |P.eval x - P.eval y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h | rfl
    · have := this y x (fun t h1 h2 => hL t (by rwa [min_comm]) (by rwa [max_comm])) h
      rwa [abs_sub_comm y x, abs_sub_comm (P.eval y)] at this
    · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hxy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hL' := hL c (by rw [min_eq_left hxy.le]; exact hc.1.le)
    (by rw [max_eq_right hxy.le]; exact hc.2.le)
  have hd' : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
    rw [hd, div_mul_cancel₀ _ hyx.ne']
  rw [abs_sub_comm x y, abs_of_pos hyx, abs_sub_comm, hd', abs_mul, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hL' hyx.le

theorem abs_sub_le_add_abs_1 (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]


theorem prime_power_window_height_bound (f H : BinaryPolynomial_1) (k : ℕ) (hk : 1 ≤ k) (a b padic_matrix_set_transform h_ne_zero_319 c0 e0 has_scaled_derivative_denominators : ℝ) (ha : 0 < a)
    (h_loc_8506 : 0 < h_ne_zero_319) (hc0 : 1 ≤ c0) (he0 : 0 < e0) (h_loc_4856 : 1 ≤ has_scaled_derivative_denominators)
    (h_le_5319 : ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ padic_matrix_set_transform * v ^ k)
    (hei_109 : ∀ u v : ℝ, |u - a * v| ≤ h_ne_zero_319 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (hch : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (has_scaled_derivative_denominators * hom_100 z ^ (1 / (4 * (k : ℝ)))) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region 1 a (h_ne_zero_319 / 2) (c0 + 2 * |b| / h_ne_zero_319))
    (h_loc_9833 : val H z ≠ 0) :
    1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ h_ne_zero_319 / 2 * z.2 ∧ hom_100 z ≤ (2 + a + h_ne_zero_319) * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ (has_scaled_derivative_denominators ^ k * 2 ^ k) ^ 4 * (2 + a + h_ne_zero_319) / e0 ^ 4 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        has_scaled_derivative_denominators ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * hom_100 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |padic_matrix_set_transform| * (z.2 : ℝ) ^ k := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb : 0 ≤ 2 * |b| / h_ne_zero_319 := by positivity
  simp only [rational_approximation_region, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz
  obtain ⟨coordinate_height_bound_one, hz2⟩ := hz
  rw [real_cast_val_eq_aeval]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, (z.1 : ℝ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, (z.2 : ℝ) = V := ⟨_, rfl⟩
  have log_height_le_of_size_bound : hom_100 z = 1 + |U| + |V| := by rw [hom_100, hU, hV]
  simp only [hU, hV] at coordinate_height_bound_one hz2 ⊢
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have h_lt_902 : c0 < V := by linarith
  have h_mem_1614 : |b| ≤ h_ne_zero_319 / 2 * V := by
    have h1 : 2 * |b| / h_ne_zero_319 < V := by linarith
    rw [div_lt_iff₀ h_loc_8506] at h1
    linarith
  have h_le_4299 : hom_100 z ≤ (2 + a + h_ne_zero_319) * V := by
    rw [log_height_le_of_size_bound, abs_of_pos hV0]
    have h_subset_92 : 0 < a * V := by positivity
    have h1 : |U| ≤ a * V + h_ne_zero_319 / 2 * V := by
      have := abs_le.1 coordinate_height_bound_one
      rw [abs_le]
      constructor <;> nlinarith [this.1, this.2]
    nlinarith
  have h_loc_11426 : 1 ≤ hom_100 z := by rw [log_height_le_of_size_bound]; linarith [abs_nonneg U, abs_nonneg V]
  have h_loc_20439 : 0 ≤ hom_100 z := by linarith
  have hchain : ∀ i, i ≤ k → |aeval ![U, V] ((pderiv 0)^[i] f)| ≤
      has_scaled_derivative_denominators ^ i * (2 * V) ^ i * hom_100 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
    intro i hi
    have h := hch z h_loc_9833 i 0
    simp only [Function.iterate_zero, id, add_zero, pow_zero, mul_one, real_cast_val_eq_aeval, hU, hV] at h
    refine h.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (hom_100 z ^ _), ← Real.rpow_mul h_loc_20439, abs_of_pos hV0]
    have h1 : hom_100 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) ≤ hom_100 z ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le h_loc_11426 ?_
      have : (i : ℝ) ≤ k := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1 + V) ^ i ≤ (2 * V) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h3 : 0 ≤ hom_100 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) := Real.rpow_nonneg h_loc_20439 _
    have h4 : 0 ≤ has_scaled_derivative_denominators ^ i := by positivity
    calc has_scaled_derivative_denominators ^ i * hom_100 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) * (1 + V) ^ i * |aeval ![U, V] f|
        ≤ has_scaled_derivative_denominators ^ i * hom_100 z ^ (1 / 4 : ℝ) * (2 * V) ^ i * |aeval ![U, V] f| := by
          gcongr
      _ = _ := by ring
  have h_loc_16869 := hei_109 U V (coordinate_height_bound_one.trans (by nlinarith)) h_lt_902
  refine ⟨hV1, coordinate_height_bound_one, h_le_4299, ?_, ?_⟩
  · have h1 := h_loc_16869.trans (hchain k le_rfl)
    have h_loc_19596 : 0 < V ^ k := by positivity
    have h2 : e0 * V ≤ has_scaled_derivative_denominators ^ k * 2 ^ k * hom_100 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
      rw [mul_pow, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ h_loc_19596
      linarith
    have h_loc_301 : (hom_100 z ^ (1 / 4 : ℝ)) ^ 4 = hom_100 z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_20439]; norm_num
    have h3 : (e0 * V) ^ 4 ≤ (has_scaled_derivative_denominators ^ k * 2 ^ k) ^ 4 * hom_100 z * |aeval ![U, V] f| ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h2 4
      rwa [show (has_scaled_derivative_denominators ^ k * 2 ^ k * hom_100 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f|) ^ 4 =
        (has_scaled_derivative_denominators ^ k * 2 ^ k) ^ 4 * (hom_100 z ^ (1 / 4 : ℝ)) ^ 4 * |aeval ![U, V] f| ^ 4 by ring,
        h_loc_301] at this
    have h4 : (e0 * V) ^ 4 ≤ (has_scaled_derivative_denominators ^ k * 2 ^ k) ^ 4 * ((2 + a + h_ne_zero_319) * V) * |aeval ![U, V] f| ^ 4 :=
      h3.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hV0
    linarith
  · have hgk : pderiv 0 ((pderiv 0)^[k - 1] f) = (pderiv 0)^[k] f := by
      rw [← Function.iterate_succ_apply' (pderiv 0), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have h_cont_63 := derivative_lower_bound_implies_expansion (specialize_binary_form V ((pderiv 0)^[k - 1] f)) U (a * V + b) (e0 * V ^ (k + 1))
      (fun t mem_base_of_mem_dvr_localizations height_pair_one => by
        rw [derivative_specialization, hgk, binary_specialization_eval]
        refine hei_109 t V ?_ h_lt_902
        have l1 : a * V - h_ne_zero_319 / 2 * V ≤ t :=
          le_trans (le_min (by linarith [(abs_le.1 coordinate_height_bound_one).1]) (by linarith [(abs_le.1 h_mem_1614).1])) mem_base_of_mem_dvr_localizations
        have exists_square_decomposition_of_quartic : t ≤ a * V + h_ne_zero_319 / 2 * V :=
          le_trans height_pair_one (max_le (by linarith [(abs_le.1 coordinate_height_bound_one).2]) (by linarith [(abs_le.1 h_mem_1614).2]))
        rw [abs_le]
        constructor <;> nlinarith)
    rw [binary_specialization_eval, binary_specialization_eval] at h_cont_63
    have hg1 := hchain (k - 1) (by omega)
    have hg2 := h_le_5319 V hV1
    have h_le_4023 : padic_matrix_set_transform * V ^ k ≤ |padic_matrix_set_transform| * V ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [sub_sub]
    refine h_cont_63.trans ((abs_sub_le_add_abs_1 _ _).trans ?_)
    linarith

theorem quadratic_bound_of_cube_le {V F K : ℝ} (hF : 0 ≤ F) (h : V ^ 3 ≤ K * F ^ 4) :
    V ≤ max 1 K * (1 + F) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have h_loc_7959 : K ≤ max 1 K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have h1 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : F ^ 4 ≤ ((1 + F) ^ 2) ^ 3 :=
    calc F ^ 4 ≤ (1 + F) ^ 4 := pow_le_pow_left₀ hF (by linarith) 4
      _ ≤ (1 + F) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + F) ^ 2) ^ 3 := by ring
  have h3 : K * F ^ 4 ≤ (max 1 K * (1 + F) ^ 2) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul (h_loc_7959.trans (le_self_pow₀ hM1 (by norm_num))) h2 (by positivity) (by positivity)
  linarith

theorem binary_value_growth_estimate (f H : BinaryPolynomial_1) (k : ℕ) (S : Set (ℚ × ℚ)) (a b padic_matrix_set_transform h_ne_zero_319 e0 has_scaled_derivative_denominators ValuationPullbackBounds BoundedProjectionData SubspaceDivisorData K1 K2 prime_level_subgroup_1 A1 : ℝ)
    (e : ℕ) (h_loc_8506 : 0 < h_ne_zero_319) (he0 : 0 < e0) (h_loc_4856 : 1 ≤ has_scaled_derivative_denominators) (h_lt_1119 : 0 ≤ K1) (hA1 : 0 < A1)
    (he1 : 1 ≤ e) (intertwine_transformed_operator : e ≤ 2) (hk : 1 ≤ k)
    (hK2 : K2 = has_scaled_derivative_denominators ^ (k - 1) * 2 ^ (k - 1) / e0) (h_loc_1336 : prime_level_subgroup_1 = |padic_matrix_set_transform| / e0)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
      1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ h_ne_zero_319 / 2 * z.2 ∧ hom_100 z ≤ A1 * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ K1 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        has_scaled_derivative_denominators ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * hom_100 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |padic_matrix_set_transform| * (z.2 : ℝ) ^ k)
    (h_loc_1261 : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ ValuationPullbackBounds * (1 + l * (w + w ^ (1 / e : ℝ))))
    (hCs : ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
      1 + B * (2 * (h_ne_zero_319 / 2) * B + (2 * (h_ne_zero_319 / 2) * B) ^ (1 / e : ℝ)) ≤ BoundedProjectionData * N ^ (3 / 4 : ℝ))
    (h_le_1259 : ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = 2 * A1 * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) + (K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) ^ (1 / e : ℝ)) ≤
        SubspaceDivisorData * N ^ (3 / 4 : ℝ))
    (N B : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
      B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) :
    (T.card : ℝ) ≤ max (max 1 K1) (max ValuationPullbackBounds 0 * max BoundedProjectionData SubspaceDivisorData) * N ^ (1 - 1 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have h_le_2502 : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 < B := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, h_loc_8439⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))) h_le_2502
  have finite_module_eq : B ^ 3 ≤ K1 * N ^ 4 := by
    obtain ⟨hs, hHs, h_loc_20310, h_loc_16392, -⟩ := hT z0 h_loc_8439
    obtain ⟨-, -, -, hV3, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z0 hs hHs
    calc B ^ 3 ≤ (z0.2 : ℝ) ^ 3 := pow_le_pow_left₀ hB0.le h_loc_16392 3
      _ ≤ K1 * |(val f z0 : ℝ)| ^ 4 := hV3
      _ ≤ K1 * N ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_loc_20310 4) h_lt_1119
  have h_loc_24899 : ∀ s w : ℝ, 0 ≤ w → (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w) →
      (T.card : ℝ) ≤ max ValuationPullbackBounds 0 * (1 + B * (w + w ^ (1 / e : ℝ))) := by
    intro s w hw hzs
    refine (h_loc_1261 s B w B T hw hB fun z hz => ⟨hzs z hz, ?_⟩).trans ?_
    · obtain ⟨-, -, -, h_loc_16392, hV2⟩ := hT z hz
      rw [abs_le]
      constructor <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (mul_nonneg hB0.le (add_nonneg hw (Real.rpow_nonneg hw _))))
  rcases le_or_gt (B ^ 3) N with eval2_smul_of_is_homogeneous | hlg
  · have h := h_loc_24899 0 (2 * (h_ne_zero_319 / 2) * B) (mul_nonneg (by positivity) hB0.le) fun z hz => by
      obtain ⟨hs, hHs, -, -, hV2⟩ := hT z hz
      obtain ⟨-, coordinate_height_bound_one, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z hs hHs
      rw [sub_zero]
      exact coordinate_height_bound_one.trans (by nlinarith)
    calc (T.card : ℝ)
        ≤ max ValuationPullbackBounds 0 * (1 + B * (2 * (h_ne_zero_319 / 2) * B + (2 * (h_ne_zero_319 / 2) * B) ^ (1 / e : ℝ))) := h
      _ ≤ max ValuationPullbackBounds 0 * (BoundedProjectionData * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCs B N e hB hN eval2_smul_of_is_homogeneous he1 intertwine_transformed_operator) (le_max_right _ _)
      _ ≤ max ValuationPullbackBounds 0 * (max BoundedProjectionData SubspaceDivisorData * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) h_le_2502)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max ValuationPullbackBounds 0 * max BoundedProjectionData SubspaceDivisorData) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_2502
  · have hAB : 0 ≤ 2 * A1 * B := by positivity
    set R : ℝ := (2 * A1 * B) ^ (1 / 4 : ℝ) with hR
    have hlo_118 : 0 ≤ R := Real.rpow_nonneg hAB _
    have h_le_7490 : R ^ 4 = 2 * A1 * B := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hAB]; norm_num
    have h_le_3638 : 0 ≤ K2 := by rw [hK2]; positivity
    have h_le_3148 : 0 ≤ prime_level_subgroup_1 := by rw [h_loc_1336]; positivity
    have hw0 : 0 ≤ K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B := by
      have : 0 ≤ N := by linarith
      positivity
    have h := h_loc_24899 b (K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) hw0 fun z hz => by
      obtain ⟨hs, hHs, h_loc_20310, h_loc_16392, hV2⟩ := hT z hz
      obtain ⟨hV1, -, h_le_4299, -, h_cont_63⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z hs hHs
      have hV0 : 0 < (z.2 : ℝ) := by linarith
      have h_loc_20439 : 0 ≤ hom_100 z := by rw [hom_100]; positivity
      have h_le_7878 : hom_100 z ^ (1 / 4 : ℝ) ≤ R := by
        rw [hR]
        refine Real.rpow_le_rpow h_loc_20439 (h_le_4299.trans ?_) (by norm_num)
        nlinarith
      have hP : 0 < e0 * (z.2 : ℝ) ^ (k + 1) := by positivity
      refine le_of_mul_le_mul_left (h_cont_63.trans ?_) hP
      have e1 : e0 * (z.2 : ℝ) ^ (k + 1) * (K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) =
          has_scaled_derivative_denominators ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) +
            |padic_matrix_set_transform| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) := by
        rw [hK2, h_loc_1336, show (z.2 : ℝ) ^ (k + 1) = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega,
          show (z.2 : ℝ) ^ k = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) by
            rw [← pow_succ]; congr 1; omega, mul_pow]
        field_simp
      rw [e1]
      have hA : 0 ≤ has_scaled_derivative_denominators ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) := by positivity
      have h_le_5090 : 1 ≤ (z.2 : ℝ) ^ 2 / B ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hB0.le h_loc_16392 2
      have h_loc_5647 : 1 ≤ (z.2 : ℝ) / B := by rw [one_le_div hB0]; exact h_loc_16392
      have t1 : has_scaled_derivative_denominators ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * hom_100 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| ≤
          has_scaled_derivative_denominators ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left h_le_7878 hA) h_loc_20310 (abs_nonneg _) (mul_nonneg hA hlo_118)).trans
          (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA hlo_118) (by linarith)) h_le_5090)
      have t2 : |padic_matrix_set_transform| * (z.2 : ℝ) ^ k ≤ |padic_matrix_set_transform| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) :=
        le_mul_of_one_le_right (by positivity) h_loc_5647
      linarith
    calc (T.card : ℝ) ≤ max ValuationPullbackBounds 0 * (1 + B * ((K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) +
          (K2 * R * N / B ^ 2 + prime_level_subgroup_1 / B) ^ (1 / e : ℝ))) := h
      _ ≤ max ValuationPullbackBounds 0 * (SubspaceDivisorData * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_le_1259 B N R e hB hN hlg.le finite_module_eq hlo_118 h_le_7490 he1 intertwine_transformed_operator) (le_max_right _ _)
      _ ≤ max ValuationPullbackBounds 0 * (max BoundedProjectionData SubspaceDivisorData * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_2502)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max ValuationPullbackBounds 0 * max BoundedProjectionData SubspaceDivisorData) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_2502

end PolynomialGrowth_1

open PolynomialGrowth_1 in
theorem binary_value_global_condition_holds : binary_value_global_condition := by
  intro h_loc_17609 h_arg_13352 differential_condition h_arg_2224 f k a hTop ha hirr exists_weighted_homogeneous_monic_relation hk h_loc_2456
  have h_loc_12608 : binary_degree_condition (2 * k + 1) f := fun m hm => by
    have h := hTop.1 m hm
    simp only [wt, mul_one] at h
    exact_mod_cast h
  have h_le_937 : divided_difference_bound f 1 (2 * k + 1) = binary_polynomial_specialization (2 * k + 1) f := by
    unfold divided_difference_bound binary_polynomial_specialization
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    simp only [wt, mul_one]
    norm_cast
  have hm' : ((binary_polynomial_specialization (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k := by
    rw [← h_le_937]; exact h_loc_2456
  obtain ⟨b, padic_matrix_set_transform, h_le_5319⟩ := exists_shifted_derivative_bound f k a hk h_loc_12608 hm'
  obtain ⟨h_ne_zero_319, c0, e0, h_loc_8506, -, hc0, he0, hT⟩ := differential_condition f 1 (2 * k + 1) a hTop one_pos ha
  have hei_109 : ∀ u v : ℝ, |u - a * v| ≤ h_ne_zero_319 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)| := by
    intro u v h1 h2
    have h := (hT u v (by simpa using h1) h2).1
    rw [h_loc_2456] at h
    have hx : ((2 * (k : ℚ) + 1 : ℚ) : ℝ) - (k : ℝ) * ((1 : ℚ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rwa [hx, Real.rpow_natCast] at h
  obtain ⟨H, has_scaled_derivative_denominators, hH, h_loc_4856, hch⟩ := h_loc_17609 f (1 / (4 * k)) (by positivity)
  obtain ⟨e, he, he1, intertwine_transformed_operator⟩ : ∃ e : ℕ, (minpoly ℚ a).natDegree = e + 1 ∧ 1 ≤ e ∧ e ≤ 2 := by
    rcases exists_weighted_homogeneous_monic_relation with h | h
    · exact ⟨1, by rw [h], le_rfl, by norm_num⟩
    · exact ⟨2, by rw [h], by norm_num, le_rfl⟩
  obtain ⟨ValuationPullbackBounds, h_loc_1261⟩ := h_arg_2224 a e hirr he
  have hA1 : 0 < 2 + a + h_ne_zero_319 := by positivity
  obtain ⟨BoundedProjectionData, hCs⟩ := small_scale_three_quarter_bound (h_ne_zero_319 / 2) (by positivity)
  obtain ⟨SubspaceDivisorData, h_le_1259⟩ := large_scale_three_quarter_bound ((has_scaled_derivative_denominators ^ k * 2 ^ k) ^ 4 * (2 + a + h_ne_zero_319) / e0 ^ 4) (2 * (2 + a + h_ne_zero_319))
    (has_scaled_derivative_denominators ^ (k - 1) * 2 ^ (k - 1) / e0) (|padic_matrix_set_transform| / e0) (by positivity) (by positivity) (by positivity)
  have exists_ad_nilpotent_eigenvector_of_row_pairings := prime_power_window_height_bound f H k hk a b padic_matrix_set_transform h_ne_zero_319 c0 e0 has_scaled_derivative_denominators ha h_loc_8506 hc0 he0 h_loc_4856 h_le_5319 hei_109 hch
  have hcb : 0 ≤ 2 * |b| / h_ne_zero_319 := by positivity
  refine ⟨h_ne_zero_319 / 2, c0 + 2 * |b| / h_ne_zero_319, by positivity, by linarith, ?_⟩
  refine h_arg_13352 f H _ (1 / 4) (max (max 1 ((has_scaled_derivative_denominators ^ k * 2 ^ k) ^ 4 * (2 + a + h_ne_zero_319) / e0 ^ 4))
    (max ValuationPullbackBounds 0 * max BoundedProjectionData SubspaceDivisorData)) 2 hH (by norm_num) ?_ ?_
    (binary_value_growth_estimate f H k _ a b padic_matrix_set_transform h_ne_zero_319 e0 has_scaled_derivative_denominators ValuationPullbackBounds BoundedProjectionData SubspaceDivisorData _ _ _ _ e h_loc_8506 he0 h_loc_4856 (by positivity) hA1 he1 intertwine_transformed_operator
      hk rfl rfl exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_1261 hCs h_le_1259)
  · intro z hz
    simp only [rational_approximation_region, Set.mem_ofPred_eq, Rat.cast_one, Real.rpow_one] at hz
    have : (1 : ℝ) ≤ z.2 := by linarith [hz.2]
    exact_mod_cast this
  · intro z hz h_loc_9833
    obtain ⟨-, -, -, hV3, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z hz h_loc_9833
    rw [Real.rpow_two]
    exact (quadratic_bound_of_cube_le (abs_nonneg _) hV3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end w_arith.Deduction_1.BinaryValues_1

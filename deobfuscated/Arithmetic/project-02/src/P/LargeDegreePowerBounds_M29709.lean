import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_extension_condition_holds_14

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem exists_linear_map_of_period_uniformization (nonvanishing_on_closed_ball_of_frequently : IsAlgClosed Ω) (hs : ∃ c : Ω, c ≠ 0 ∧ b c < 1) (r s : ℝ≥0) (h : r < s) :
    ∃ c : Ω, r < b c ∧ b c < s := by
  obtain ⟨t, exc_101, mem_base_of_mem_dvr_localizations⟩ := hs
  have hs0 : 0 < s := zero_le.trans_lt h
  have hbt : 0 < b t := pos_iff_ne_zero.2 ((map_ne_zero b).2 exc_101)
  rcases eq_zero_or_pos r with rfl | hr
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs0 mem_base_of_mem_dvr_localizations
    exact ⟨t ^ n, by rw [map_pow]; exact pow_pos hbt n, by rwa [map_pow]⟩
  · have hq : r / s < 1 := (div_lt_iff₀ hs0).2 (by rwa [one_mul])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hbt hq
    have form_nonneg_of_mem : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      exact lt_asymm hn mem_base_of_mem_dvr_localizations
    obtain ⟨ρ, hρ⟩ := @IsAlgClosed.exists_pow_nat_eq Ω _ nonvanishing_on_closed_ball_of_frequently t n (Nat.pos_of_ne_zero form_nonneg_of_mem)
    have hb : b ρ ^ n = b t := by rw [← map_pow, hρ]
    have h1 : r / s < b ρ := lt_of_pow_lt_pow_left₀ n zero_le (hb ▸ hn)
    have h2 : b ρ < 1 := (pow_lt_one_iff_of_nonneg zero_le form_nonneg_of_mem).1 (hb ▸ mem_base_of_mem_dvr_localizations)
    have h_lt_505 : 0 < b ρ := zero_le.trans_lt h1
    have hu : 1 < (b ρ)⁻¹ := (one_lt_inv₀ h_lt_505).2 h2
    obtain ⟨m, hm1, par_101⟩ := NNReal.exists_mem_Ico_zpow hr.ne' hu
    refine ⟨ρ⁻¹ ^ (m + 1), ?_, ?_⟩
    · rw [map_zpow₀, map_inv₀]; exact par_101
    · rw [map_zpow₀, map_inv₀, zpow_add_one₀ (inv_ne_zero h_lt_505.ne')]
      calc (b ρ)⁻¹ ^ m * (b ρ)⁻¹ ≤ r * (b ρ)⁻¹ := mul_le_mul_of_nonneg_right hm1 zero_le
        _ < s := by rw [mul_inv_lt_iff₀ h_lt_505, mul_comm]; exact (div_lt_iff₀ hs0).1 h1

def large_degree_power_bounds (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : Set ℝ≥0 :=
  {x | ∃ c : Ω, c ≠ 0 ∧ b c = x ∧ f / algebraMap Ω F c ∈ V}

def size (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : ℝ≥0 := sInf (large_degree_power_bounds b V f)

theorem auxiliary_index_card_le {V : ValuationSubring F} {f : F} {c : Ω} (hc : c ≠ 0)
    (hf : f / algebraMap Ω F c ∈ V) : size b V f ≤ b c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl, hf⟩

theorem nonempty_blowup_comparison {V : ValuationSubring F} (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) (f : F) :
    (large_degree_power_bounds b V f).Nonempty := by
  obtain ⟨c, hc, h⟩ := hF f
  refine ⟨b c⁻¹, c⁻¹, inv_ne_zero hc, rfl, ?_⟩
  rwa [map_inv₀, div_inv_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]

section

variable {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1)
  (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V)
  (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s)

omit [Field F] [Algebra Ω F] in
theorem le_of_dense_upper_bounds (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s) {x y : ℝ≥0}
    (h : ∀ c : Ω, x < b c → y ≤ b c) : y ≤ x := by
  by_contra hxy
  obtain ⟨c, h1, h2⟩ := hd x y (not_le.1 hxy)
  exact absurd (h c h1) (not_le.2 h2)

include hV in
theorem mono {f : F} {c c' : Ω} (hc : c ≠ 0) (hc' : c' ≠ 0) (hf : f / algebraMap Ω F c ∈ V)
    (h : b c ≤ b c') : f / algebraMap Ω F c' ∈ V := by
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  have hA' : algebraMap Ω F c' ≠ 0 := (map_ne_zero _).2 hc'
  have h1 : algebraMap Ω F (c / c') ∈ V := (hV _).2 (by
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc'))]; exact h)
  have e : f / algebraMap Ω F c' = f / algebraMap Ω F c * algebraMap Ω F (c / c') := by
    rw [map_div₀]; field_simp
  rw [e]; exact mul_mem hf h1

include hV hF in
theorem mem_of_sub_scalar_valuation_lt_one {f : F} {c : Ω} (h : size b V f < b c) : f / algebraMap Ω F c ∈ V := by
  obtain ⟨x, ⟨d, has_matrix_derivative_at_ratio, rfl, hfd⟩, hx⟩ := exists_lt_of_csInf_lt (nonempty_blowup_comparison hF f) h
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx
  exact mono hV has_matrix_derivative_at_ratio hc hfd hx.le

theorem inv_mem_of_residue_ne_zero {f : F} {c : Ω} (hc : c ≠ 0) (h : b c < size b V f) :
    algebraMap Ω F c / f ∈ V := by
  rcases V.mem_or_inv_mem (f / algebraMap Ω F c) with h' | h'
  · exact absurd (auxiliary_index_card_le hc h') (not_le.2 h)
  · rwa [inv_div] at h'

include hV hF hd in
theorem size_algebra_map (a : Ω) : size b V (algebraMap Ω F a) = b a := by
  apply le_antisymm
  · refine le_of_dense_upper_bounds hd fun c hc => ?_
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine auxiliary_index_card_le hc0 ?_
    rw [← map_div₀]
    refine (hV _).2 ?_
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0))]
    exact hc.le
  · refine le_csInf (nonempty_blowup_comparison hF _) fun x ⟨d, has_matrix_derivative_at_ratio, hx, hm⟩ => ?_
    rw [← hx]
    rw [← map_div₀, hV, map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 has_matrix_derivative_at_ratio))] at hm
    exact hm

include hV hF hd in
theorem size_zero_1 : size b V (0 : F) = 0 := by
  simpa using size_algebra_map hV hF hd (0 : Ω)

include hV hF hd in
theorem alg_of_size_add_1 (f g : F) : size b V (f + g) ≤ max (size b V f) (size b V g) :=
  le_of_dense_upper_bounds hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine auxiliary_index_card_le hc0 ?_
    rw [add_div]
    exact add_mem (mem_of_sub_scalar_valuation_lt_one hV hF (lt_of_le_of_lt (le_max_left _ _) hc))
      (mem_of_sub_scalar_valuation_lt_one hV hF (lt_of_le_of_lt (le_max_right _ _) hc))

include hV hF hd in
theorem size_mul_le (f g : F) : size b V (f * g) ≤ size b V f * size b V g :=
  le_of_dense_upper_bounds hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hpc : 0 < b c := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0)
    obtain ⟨c1, h1, h2⟩ : ∃ c1 : Ω, size b V f < b c1 ∧ b c1 * size b V g < b c := by
      rcases eq_zero_or_pos (size b V g) with h0 | h0
      · obtain ⟨c1, h1, -⟩ := hd (size b V f) (size b V f + 1) (lt_add_one _)
        exact ⟨c1, h1, by rw [h0, mul_zero]; exact hpc⟩
      · obtain ⟨c1, h1, h2⟩ := hd (size b V f) (b c / size b V g) (by rwa [lt_div_iff₀ h0])
        exact ⟨c1, h1, by rwa [lt_div_iff₀ h0] at h2⟩
    have hc1 : c1 ≠ 0 := by
      rintro rfl
      simp at h1
    have hp1 : 0 < b c1 := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc1)
    have h3 : size b V g < b (c / c1) := by
      rw [map_div₀, lt_div_iff₀ hp1, mul_comm]; exact h2
    have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
    have hA1 : algebraMap Ω F c1 ≠ 0 := (map_ne_zero _).2 hc1
    have e : f * g / algebraMap Ω F c =
        f / algebraMap Ω F c1 * (g / algebraMap Ω F (c / c1)) := by
      rw [map_div₀]; field_simp
    refine auxiliary_index_card_le hc0 ?_
    rw [e]
    exact mul_mem (mem_of_sub_scalar_valuation_lt_one hV hF h1) (mem_of_sub_scalar_valuation_lt_one hV hF h3)

include hV hF hd in
theorem mul_size_le_size_mul (f g : F) : size b V f * size b V g ≤ size b V (f * g) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [size_zero_1 hV hF hd, zero_mul]; exact zero_le
  refine le_of_dense_upper_bounds hd fun c hc => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hfg := mem_of_sub_scalar_valuation_lt_one hV hF hc
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hg0 : 0 < size b V g := by
    rcases eq_zero_or_pos (size b V g) with h0 | h0
    · rw [h0, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · exact h0
  obtain ⟨d, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := hd (b c / size b V g) (size b V f) (by rwa [div_lt_iff₀ hg0])
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    simp at exists_normalized_moment_derivative
  have hpd : 0 < b d := pos_iff_ne_zero.2 ((map_ne_zero b).2 has_matrix_derivative_at_ratio)
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
  have valuation_test_element : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 has_matrix_derivative_at_ratio
  have e : g / algebraMap Ω F (c / d) =
      f * g / algebraMap Ω F c * (algebraMap Ω F d / f) := by
    rw [map_div₀]; field_simp
  have hm : g / algebraMap Ω F (c / d) ∈ V := by
    rw [e]; exact mul_mem hfg (inv_mem_of_residue_ne_zero has_matrix_derivative_at_ratio has_deriv_at_linear_mul_difference)
  have h4 := auxiliary_index_card_le (b := b) (div_ne_zero hc0 has_matrix_derivative_at_ratio) hm
  rw [map_div₀, le_div_iff₀ hpd] at h4
  rw [div_lt_iff₀ hg0] at exists_normalized_moment_derivative
  exact absurd (lt_of_lt_of_le exists_normalized_moment_derivative (by rw [mul_comm]; exact h4)) (lt_irrefl _)

def val : Valuation F ℝ≥0 where
  toFun := size b V
  map_zero' := size_zero_1 hV hF hd
  map_one' := by simpa using size_algebra_map hV hF hd (1 : Ω)
  map_mul' f g := le_antisymm (size_mul_le hV hF hd f g) (mul_size_le_size_mul hV hF hd f g)
  map_add_le_max' := alg_of_size_add_1 hV hF hd

end

end valuation_extension_condition_holds_14

theorem valuation_extension_condition_holds_14 : valuation_extension_condition_18 := by
  intro _
  unfold valuation_extension_condition_24 universal_valuation_condition
  intro L Ω F _ _ _ _ _ b hb V hV hF
  have hd := valuation_extension_condition_holds_14.exists_linear_map_of_period_uniformization (b := b) hb.closed hb.small
  refine ⟨valuation_extension_condition_holds_14.val hV hF hd, fun c => valuation_extension_condition_holds_14.size_algebra_map hV hF hd c, fun f => ⟨?_, ?_⟩⟩
  · intro h
    change valuation_extension_condition_holds_14.size b V f < 1 at h
    have := valuation_extension_condition_holds_14.mem_of_sub_scalar_valuation_lt_one hV hF (f := f) (c := (1 : Ω)) (by simpa using h)
    simpa using this
  · intro h
    change valuation_extension_condition_holds_14.size b V f ≤ 1
    exact (valuation_extension_condition_holds_14.auxiliary_index_card_le (b := b) (c := (1 : Ω)) one_ne_zero (by simpa using h)).trans
      (by simp)

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound

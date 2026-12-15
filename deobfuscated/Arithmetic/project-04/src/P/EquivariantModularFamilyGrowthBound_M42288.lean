module
public import P.EquivariantSeminormEstimate_M10120
public import P.ModularImLeMax_M34838

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma base_point_re_eq_zero : upper_half_plane_point_1.re = 0 := by
  simp [upper_half_plane_point_1, UpperHalfPlane.re]

private lemma base_point_im_eq_three_halves : upper_half_plane_point_1.im = 3 / 2 := by
  simp [upper_half_plane_point_1, UpperHalfPlane.im]

private lemma dist_upper_point_le {ζ : ℍ} (twisted_real_part_cosine_bound : |ζ.re| ≤ 1 / 2) (has_fderiv_at_im_of_has_deriv_at : 1 / 2 ≤ ζ.im)
    (h_cont_127 : ζ.im ≤ 1) : dist ζ upper_half_plane_point_1 ≤ 9 / 5 := by
  have h_loc_14828 : ζ.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg ζ.re, sq_abs ζ.re]
  have hc : Real.cosh (dist ζ upper_half_plane_point_1) ≤ 11 / 6 := by
    rw [cosh_dist', base_point_re_eq_zero, base_point_im_eq_three_halves, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 has_fderiv_at_im_of_has_deriv_at) (sub_nonneg.2 h_cont_127)]
  have hb : 11 / 6 < Real.cosh (9 / 5) := by
    rw [Real.cosh_eq]
    have h1 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5)
    have h2 := Real.exp_pos (-(9 / 5))
    nlinarith
  by_contra h
  have h' : |(9 / 5 : ℝ)| < |dist ζ upper_half_plane_point_1| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 5), abs_of_nonneg dist_nonneg]
    exact not_le.1 h
  have := Real.cosh_lt_cosh.2 h'
  linarith

private lemma compact_upper_half_plane_rectangle : IsCompact {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
      ((isClosed_le continuous_const continuous_im).inter
          (isClosed_le continuous_im continuous_const))
  · refine (Metric.isBounded_closedBall (x := upper_half_plane_point_1) (r := 9 / 5)).subset fun ζ hζ ↦ ?_
    exact Metric.mem_closedBall.2 (dist_upper_point_le hζ.1 hζ.2.1 hζ.2.2)

private lemma imaginary_part_max_le_exp {z ζ : ℍ} {ρ : ℝ} (hz : 1 / 2 ≤ z.im) (hz' : z.im ≤ 1)
    (hd : dist ζ z < ρ) : max ζ.im ζ.im⁻¹ ≤ 2 * Real.exp ρ := by
  have he : Real.exp (dist ζ z) ≤ Real.exp ρ := Real.exp_le_exp.2 hd.le
  have h1 := im_le_im_mul_exp_dist ζ z
  have h2 := im_le_im_mul_exp_dist z ζ
  rw [dist_comm] at h2
  have hpos := ζ.im_pos
  have hep := Real.exp_pos ρ
  have hed := Real.exp_pos (dist ζ z)
  refine max_le ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left he z.im_pos.le]
  · apply inv_le_of_inv_le₀ (by positivity)
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he hpos.le]

private lemma max_pow_le_exp_log_bound {C k y : ℝ} (hC : 0 < C) (hk : 0 ≤ k) (hy : 0 < y) :
    C * max y y⁻¹ ^ k ≤ Real.exp (Real.log C + k * |Real.log y|) := by
  have hm : max y y⁻¹ ≤ Real.exp |Real.log y| := by
    refine max_le ?_ ?_
    · calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
        _ ≤ _ := Real.exp_le_exp.2 (le_abs_self _)
    · calc y⁻¹ = Real.exp (-Real.log y) := by rw [Real.exp_neg, Real.exp_log hy]
        _ ≤ _ := Real.exp_le_exp.2 (neg_le_abs _)
  have h_lt_203 : 0 < max y y⁻¹ := lt_max_of_lt_left hy
  calc C * max y y⁻¹ ^ k ≤ C * Real.exp |Real.log y| ^ k := by
        gcongr
    _ = Real.exp (Real.log C + k * |Real.log y|) := by
      rw [Real.exp_add, Real.exp_log hC, ← Real.exp_mul, mul_comm |Real.log y| k]

theorem equivariant_modular_family_growth_bound {G : Type*} [Group G] [Fintype G]
    (π : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) {k T : ℝ} {M : ℕ}
    (hF : ∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) (hbdd : ∀ g, IsBoundedAtImInfty (F g))
    (hk : 0 ≤ k) (hT : 1 ≤ T) (hM : 0 < M)
    (hequiv : ∀ g (γ : SL(2, ℤ)) z, truncated_series_seminorm k (F g) (γ • z) = truncated_series_seminorm k (F (g * π γ)) z)
    (h_loc_18314 : ∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧
      ∀ γ ∈ t, π γ = h ∧ ∀ i j, |(γ i j : ℝ)| ≤ T) :
    ∃ w ∈ Metric.ball upper_half_plane_point_1 (1 / 5), ∀ g (ζ : ℍ), truncated_series_seminorm k (F g) ζ ^ Fintype.card G ≤
      (∏ g', truncated_series_seminorm k (F g') w) *
        Real.exp (Fintype.card G *
            (k * |Real.log ζ.im| + coefficient_growth_factor k T M (Fintype.card G))) := by
  classical
  have hK := compact_upper_half_plane_rectangle
  have hI : (⟨I, by simp⟩ : ℍ) ∈ {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1} := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [UpperHalfPlane.re, UpperHalfPlane.im]
  have hmax : ∀ g, ∃ x ∈ {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1},
      IsMaxOn (fun ζ ↦ ‖F g ζ‖) {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1} x :=
    fun g ↦ hK.exists_isMaxOn ⟨_, hI⟩ (continuous_norm.comp (hF g).continuous).continuousOn
  choose bounded_complexity_polynomial_locus h_arg_7101 h_arg_406 using hmax
  obtain ⟨g₀, -, hg₀⟩ := Finset.exists_max_image Finset.univ (fun g ↦ ‖F g (bounded_complexity_polynomial_locus g)‖)
    ⟨1, Finset.mem_univ _⟩
  obtain ⟨h_loc_484, h_loc_24426, h_arg_14076⟩ := h_arg_7101 g₀
  have hC : ∀ g (ζ : ℍ), |ζ.re| ≤ 1 / 2 → 1 / 2 ≤ ζ.im → ζ.im ≤ 1 → ‖F g ζ‖ ≤ ‖F g₀ (bounded_complexity_polynomial_locus g₀)‖ :=
    fun g ζ h1 h2 h3 ↦ (isMaxOn_iff.1 (h_arg_406 g) ζ ⟨h1, h2, h3⟩).trans (hg₀ g (Finset.mem_univ _))
  have height_bound_scaled_monomial := bounded_equivariant_family_estimate π F hk hF hbdd hequiv hC
  rcases (norm_nonneg (F g₀ (bounded_complexity_polynomial_locus g₀))).eq_or_lt with h0 | h_lt_213
  · refine ⟨upper_half_plane_point_1, Metric.mem_ball_self (by norm_num), fun g ζ ↦ ?_⟩
    have hle : truncated_series_seminorm k (F g) ζ ≤ 0 := by simpa [← h0] using height_bound_scaled_monomial g ζ
    have has_independent_restrictions : 0 ≤ truncated_series_seminorm k (F g) ζ :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ζ.im_pos.le k)
    rw [le_antisymm hle has_independent_restrictions, zero_pow Fintype.card_pos.ne']
    refine mul_nonneg (Finset.prod_nonneg fun g' _ ↦ ?_) (Real.exp_pos _).le
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le k)
  set z := bounded_complexity_polynomial_locus g₀ with h_arg_1171
  set C := ‖F g₀ z‖ with h_loc_13171
  have h_loc_8439 : F g₀ z ≠ 0 := norm_pos_iff.1 h_lt_213
  have h_loc_3903 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_lt_780 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  set ρ := 2 * Real.log T + 4 with h_loc_19799
  have hρ : 0 < ρ := by linarith
  set S := Real.log C + k * (ρ + Real.log 2) with h_loc_17124
  have hS : ∀ ζ ∈ Metric.ball z ρ, truncated_series_seminorm k (F g₀) ζ ≤ Real.exp S := by
    intro ζ hζ
    have hm := imaginary_part_max_le_exp h_loc_24426 h_arg_14076 (Metric.mem_ball.1 hζ)
    have h_lt_203 : 0 < max ζ.im ζ.im⁻¹ := lt_max_of_lt_left ζ.im_pos
    refine (height_bound_scaled_monomial g₀ ζ).trans ?_
    calc C * max ζ.im ζ.im⁻¹ ^ k ≤ C * (2 * Real.exp ρ) ^ k := by gcongr
      _ = Real.exp S := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul two_ne_zero (Real.exp_pos ρ).ne',
          Real.log_exp, h_loc_17124, Real.exp_add, Real.exp_log h_lt_213]
        congr 2
        ring
  clear_value S
  have h_le_7424 : ∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧
      ∀ γ ∈ t, π γ = h ∧ dist z (γ • upper_half_plane_point_1) + 1 / 5 ≤ ρ := by
    intro h
    obtain ⟨t, h_le_2318, ht⟩ := h_loc_18314 h
    refine ⟨t, h_le_2318, fun γ hγ ↦ ⟨(ht γ hγ).1, ?_⟩⟩
    have h1 := dist_upper_point_le h_loc_484 h_loc_24426 h_arg_14076
    have h2 := dist_smul_le_log_entry_bound hT (ht γ hγ).2
    have h3 := dist_triangle z upper_half_plane_point_1 (γ • upper_half_plane_point_1)
    linarith
  obtain ⟨w, hw, hw0, hsum⟩ :=
    equivariant_seminorm_estimate π F hF hk hρ hM hequiv h_loc_8439 hS h_le_7424
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM
  have hA : S - Real.log (truncated_series_seminorm k (F g₀) z) ≤ k * (ρ + 2 * Real.log 2) := by
    have exh_100 : Real.log (truncated_series_seminorm k (F g₀) z) = Real.log C + k * Real.log z.im := by
      rw [truncated_series_seminorm, Real.log_mul h_lt_213.ne' (Real.rpow_pos_of_pos z.im_pos k).ne',
        Real.log_rpow z.im_pos]
    have h_loc_12021 : -Real.log 2 ≤ Real.log z.im := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    rw [exh_100, h_loc_17124]
    nlinarith
  have h_le_7268 : Real.log (Real.cosh (ρ / 2)) ≤ ρ / 2 := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _), Real.cosh_eq]
    have : Real.exp (-(ρ / 2)) ≤ Real.exp (ρ / 2) := Real.exp_le_exp.2 (by linarith)
    linarith
  have h_loc_16323 : Real.exp ρ = Real.exp 4 * T ^ 2 := by
    have h2 : Real.exp (2 * Real.log T) = T ^ 2 := by
      rw [← Real.log_rpow (by linarith), Real.exp_log (by positivity)]
      norm_num
    rw [h_loc_19799, Real.exp_add, h2, mul_comm]
  have h_loc_21203 : Real.sinh (ρ / 2) ^ 2 ≤ Real.exp ρ / 4 := by
    have h0 : 0 ≤ Real.sinh (ρ / 2) := Real.sinh_nonneg_iff.2 (by linarith)
    have h1 : Real.sinh (ρ / 2) ≤ Real.exp (ρ / 2) / 2 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-(ρ / 2))]
    have h2 : Real.exp ρ = Real.exp (ρ / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    nlinarith
  have h_le_5171 : 1 / 100 ≤ Real.sinh (1 / 10) ^ 2 := by
    have := Real.self_le_sinh_iff.2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith
  have hpi := Real.pi_pos
  have hL : S - Real.log (truncated_series_seminorm k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2)) ≤
      2 * k * (2 * Real.log T + 5) := by
    nlinarith [mul_le_mul_of_nonneg_left h_le_7268 hk]
  have hV : 4 * Real.pi * Real.sinh (ρ / 2) ^ 2 ≤ Real.pi * (Real.exp 4 * T ^ 2) := by
    rw [← h_loc_16323]
    nlinarith
  have hD : Real.pi / 25 ≤ 4 * Real.pi * Real.sinh (1 / 10) ^ 2 := by nlinarith
  have h_lt_325 : 0 ≤ 2 * k * (2 * Real.log T + 5) := by positivity
  have hbound : ∑ g, (S - Real.log (truncated_series_seminorm k (F g) w)) ≤
      (Fintype.card G : ℝ) * coefficient_growth_factor k T M (Fintype.card G) := by
    refine hsum.trans ?_
    calc _ ≤ 2 * (2 * k * (2 * Real.log T + 5)) * (Real.pi * (Real.exp 4 * T ^ 2)) /
          (M * (Real.pi / 25)) := by
          apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
          exact mul_le_mul (by linarith) hV (by positivity) (by positivity)
      _ = _ := by
          unfold coefficient_growth_factor
          field_simp
          ring
  have h_loc_21451 : S ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g', Real.log (truncated_series_seminorm k (F g') w) +
      coefficient_growth_factor k T M (Fintype.card G) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbound
    have key : (S - coefficient_growth_factor k T M (Fintype.card G)) * Fintype.card G ≤
        ∑ g', Real.log (truncated_series_seminorm k (F g') w) := by linarith
    have := (le_div_iff₀ hn).2 key
    rw [inv_mul_eq_div]
    linarith
  have hCS : Real.log C ≤ S := by
    rw [h_loc_17124]
    nlinarith [mul_nonneg hk (by linarith : 0 ≤ ρ + Real.log 2)]
  have h_loc_10126 : ∀ g', 0 < truncated_series_seminorm k (F g') w := fun g' ↦
    mul_pos (norm_pos_iff.2 (hw0 g')) (Real.rpow_pos_of_pos w.im_pos k)
  have height_bound_prod : ∏ g', truncated_series_seminorm k (F g') w
      = Real.exp (∑ g', Real.log (truncated_series_seminorm k (F g') w)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun g' _ ↦ (Real.exp_log (h_loc_10126 g')).symm
  refine ⟨w, hw, fun g ζ ↦ ?_⟩
  have h1 : truncated_series_seminorm k (F g) ζ ≤ Real.exp (S + k * |Real.log ζ.im|) :=
    (height_bound_scaled_monomial g ζ).trans
        ((max_pow_le_exp_log_bound h_lt_213 hk ζ.im_pos).trans (Real.exp_le_exp.2 (by linarith)))
  have has_independent_restrictions : 0 ≤ truncated_series_seminorm k (F g) ζ :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ζ.im_pos.le k)
  calc truncated_series_seminorm k (F g) ζ ^ Fintype.card G
      ≤ Real.exp (S + k * |Real.log ζ.im|) ^ Fintype.card G :=
        pow_le_pow_left₀ has_independent_restrictions h1 _
    _ = Real.exp (Fintype.card G * (S + k * |Real.log ζ.im|)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (∑ g', Real.log (truncated_series_seminorm k (F g') w) +
          Fintype.card G * (k * |Real.log ζ.im| + coefficient_growth_factor k T M (Fintype.card G))) := by
        rw [Real.exp_le_exp]
        have key : (Fintype.card G : ℝ) * ((Fintype.card G : ℝ)⁻¹ *
            ∑ g', Real.log (truncated_series_seminorm k (F g') w))
                = ∑ g', Real.log (truncated_series_seminorm k (F g') w) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
        have := mul_le_mul_of_nonneg_left h_loc_21451 hn.le
        linarith
    _ = _ := by rw [Real.exp_add, height_bound_prod]

end UpperHalfPlane


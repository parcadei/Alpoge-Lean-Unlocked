import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

namespace polynomial_property_of_submodule

lemma triple_product_le_of_full_bound (h T d μ η r : ℝ) (hd : 0 ≤ d) (hη : 0 < η)
    (hr : 3 ≤ r) (h_ne_zero_748 : μ * r ≤ d) (hS : h * T ≤ (μ + η) * d) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have h3 : 3 * μ ≤ d := by
    rcases le_or_gt 0 μ with h0 | h0
    · nlinarith
    · linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hd, mul_nonneg hη.le hd]

lemma triple_product_le_of_single_loss (h T x d μ η : ℝ) (hη : 0 < η) (h_le_3447 : η ≤ 1)
    (hμ : -η ≤ μ) (hx : h * x ≤ η ^ 2) (hS : h * (T - x) ≤ (μ + η) * (d - μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_le_3447 hη.le
  nlinarith [sq_nonneg (2 * d - 3 * μ), sq_nonneg μ]

lemma error_product_le (h x c2 u μ η : ℝ) (hh : 0 < h) (hη : 0 < η) (hμ : -η ≤ μ)
    (hu : u = μ * 2) (hdisc : h * (2 * x - c2) ≤ η) (hidx : h * c2 ≤ u ^ 2)
    (mat_106 : 0 < c2 → 0 ≤ u → 3 * x ≤ c2) :
    h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2 := by
  subst hu
  by_cases hc : 0 < c2
  · by_cases hu0 : 0 ≤ μ * 2
    · have := mul_le_mul_of_nonneg_left (mat_106 hc hu0) hh.le
      nlinarith [sq_nonneg η]
    · have hμ0 : μ < 0 := by linarith
      have : μ ^ 2 ≤ η ^ 2 := by nlinarith
      nlinarith
  · have : h * c2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hc)
    nlinarith [sq_nonneg μ, sq_nonneg η]

lemma triple_product_le_of_double_loss (h T x d μ η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (h_le_3447 : η ≤ 1)
    (hμ : -η ≤ μ) (h3 : 3 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (μ + η) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_le_3447 hη.le
  have spe_100 : 0 ≤ (d - μ) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le hd]

lemma triple_product_le_of_square_bound (h T x d μ η : ℝ) (hη : 0 < η) (h_le_3447 : η ≤ 1)
    (h3 : d < 3 * μ) (h2 : 2 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (d - 2 * μ) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left h_le_3447 hη.le
  have spe_100 : 0 ≤ (4 * μ - d) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le (show 0 ≤ d by linarith)]

end polynomial_property_of_submodule

theorem polynomial_property_of_submodule : prime_polynomial_reduction_2 := by
  intro hI hF hS hP K W N _ _ _ _ _ Z int_109
  have : Module.Finite K W := int_109.fin
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z int_109
  have hh : 0 < Z.B Z.H Z.H := int_109.cont_diff_and_polynomial_of_linear_generators.1
  have con_105 : ∀ A A' : Submodule K W,
      coefficient_bound_of_algebraic_independence Z 0 A A' = Z.B Z.H (Z.c A') - Z.B Z.H (Z.c A) := by
    intro A A'; simp [coefficient_bound_of_algebraic_independence]
  have hd : 0 ≤ Z.B Z.H (Z.c ⊤) := by
    have := int_109.pos ⊥; rwa [int_109.bot.1, map_zero] at this
  by_cases htop : (⊤ : Submodule K W) = ⊥
  · rw [htop, int_109.bot.1, int_109.bot.2]; simp
  apply le_of_forall_pos_le_add
  intro ε hε
  have h_lt_284 : 0 < 3 * Z.B Z.H (Z.c ⊤) + 14 := by linarith
  obtain ⟨η, hη, h_le_3447, h_le_4691⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) ≤ ε := by
    refine ⟨min 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14)), lt_min one_pos (div_pos hε h_lt_284),
      min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14))
    rwa [le_div_iff₀ h_lt_284] at this
  suffices key : 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2 +
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) by linarith
  obtain ⟨A1, μ, hlt, h_arg_6514, hμ, szp_100, h_loc_11385, hdisc⟩ :=
    hF K W N Z int_109 ⊥ (fun e => htop e.symm) η hη
  have hrk : exi_111 (⊥ : Submodule K W) A1 = (finrank K A1 : ℝ) := by
    simp [exi_111, finrank_bot]
  rw [con_105, int_109.bot.1, map_zero, sub_zero, hrk] at h_arg_6514
  simp only [scaled_ball_mean_le_integral, hrk, int_109.bot.1, int_109.bot.2, sub_zero] at hdisc
  have hr0 : 0 < finrank K A1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  have h_loc_19185 := int_109.pos A1
  have hidx1 : Z.B Z.H Z.H * Z.B (Z.c A1) (Z.c A1) ≤ Z.B Z.H (Z.c A1) ^ 2 := by
    have := hidx 0 le_rfl (Z.c A1)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  rcases (by omega : finrank K A1 = 1 ∨ finrank K A1 = 2 ∨ 3 ≤ finrank K A1)
    with hr | hr | hr
  ·
    rw [hr, Nat.cast_one, mul_one] at h_arg_6514
    have exists_square_parameter_configuration := int_109.step ⊥ A1 bot_le (by rw [hrk, hr, Nat.cast_one])
    rw [int_109.bot.1, int_109.bot.2, sub_zero, sub_zero] at exists_square_parameter_configuration
    have h_loc_17868 := int_109.line A1 (Z.c A1) hr (by rw [sub_self]; exact int_109.zero)
    have hx : Z.B Z.H Z.H * Z.ch A1 ≤ η ^ 2 := by
      rw [exists_square_parameter_configuration]
      by_cases hc : Z.B (Z.c A1) (Z.c A1) ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hc, sq_nonneg η]
      · replace hc := not_le.mp hc
        have hf : Z.B Z.f (Z.c A1) ≤ 0 := by
          by_contra hf; replace hf := not_le.mp hf; exact absurd (h_loc_17868 hf) (not_le.mpr hc)
        have hu : Z.B Z.H (Z.c A1) < 0 := by
          by_contra hu; replace hu := not_lt.mp hu
          have := hcone Z.H (Z.c A1) hh he hc hu; linarith
        nlinarith
    have hs1 := hS K W N Z int_109 A1 (μ + η) h_loc_11385
    rw [con_105, h_arg_6514] at hs1
    exact polynomial_property_of_submodule.triple_product_le_of_single_loss _ _ _ _ μ η hη h_le_3447 hμ hx hs1
  ·
    rw [hr, Nat.cast_ofNat] at h_arg_6514 hdisc
    have hx := polynomial_property_of_submodule.error_product_le _ _ _ _ μ η hh hη hμ h_arg_6514 hdisc hidx1
      (hP K W N Z int_109 A1 hr)
    by_cases h3 : 3 * μ ≤ Z.B Z.H (Z.c ⊤)
    · have hs1 := hS K W N Z int_109 A1 (μ + η) h_loc_11385
      rw [con_105, h_arg_6514, mul_comm μ 2] at hs1
      exact polynomial_property_of_submodule.triple_product_le_of_double_loss _ _ _ _ μ η hd hη h_le_3447 hμ h3 hx hs1
    · replace h3 := not_le.mp h3
      have h2 : 2 * μ ≤ Z.B Z.H (Z.c ⊤) := by linarith
      have hyp : ∀ A'', A1 ≤ A'' →
          coefficient_bound_of_algebraic_independence Z 0 A1 A'' ≤ (Z.B Z.H (Z.c ⊤) - 2 * μ) * exi_111 A1 A'' := by
        intro A'' h_loc_22028
        rw [con_105]
        rcases eq_or_lt_of_le h_loc_22028 with heq | hlt'
        · subst heq; simp [exi_111]
        · have h_loc_22443 := Submodule.finrank_lt_finrank_of_lt hlt'
          have h1 : 1 ≤ exi_111 A1 A'' := by
            unfold exi_111
            have : (finrank K A1 : ℝ) + 1 ≤ finrank K A'' := by exact_mod_cast h_loc_22443
            linarith
          have := int_109.pos A''
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
      have hs1 := hS K W N Z int_109 A1 _ hyp
      rw [con_105, h_arg_6514, mul_comm μ 2] at hs1
      exact polynomial_property_of_submodule.triple_product_le_of_square_bound _ _ _ _ μ η hη h_le_3447 h3 h2 hx hs1
  ·
    have hs1 := hS K W N Z int_109 ⊥ (μ + η) szp_100
    rw [con_105, int_109.bot.1, int_109.bot.2, map_zero, sub_zero, sub_zero] at hs1
    have hr' : (3 : ℝ) ≤ finrank K A1 := by exact_mod_cast hr
    exact polynomial_property_of_submodule.triple_product_le_of_full_bound _ _ _ μ η _ hd hη hr' (h_arg_6514 ▸ h_loc_19185) hs1

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

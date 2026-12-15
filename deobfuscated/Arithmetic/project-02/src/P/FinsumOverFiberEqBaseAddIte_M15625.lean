import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

namespace finsum_over_fiber_eq_base_add_ite

theorem app_100 (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (h_le_3447 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (h_loc_9494 : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have h_le_3190 : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 h_loc_9494)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have spe_100 : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 spe_100 hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have h_le_3190 : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR h_le_3190]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right h_loc_9494 hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have hlo_118 : 0 ≤ R := by linarith
  have abv_100 : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right h_le_3447 hlo_118]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hlo_118 hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem total_degree_add_le_of_le (Z : RankLevelSizeBounds K W N) (A A₁ : Submodule K W) :
    coefficient_bound_of_algebraic_independence Z 0 A ⊤ = coefficient_bound_of_algebraic_independence Z 0 A A₁ + coefficient_bound_of_algebraic_independence Z 0 A₁ ⊤ := by
  simp only [coefficient_bound_of_algebraic_independence, map_sub, zero_mul, add_zero]
  ring

theorem coefficient_bound_zero_top_nonneg (Z : RankLevelSizeBounds K W N) (int_109 : Z.EquivariantRadialContraction) (A : Submodule K W) :
    0 ≤ coefficient_bound_of_algebraic_independence Z 0 A ⊤ := by
  have := int_109.pos A
  simp only [coefficient_bound_of_algebraic_independence, map_sub, zero_mul, add_zero]
  linarith

theorem prime_specialization_of_uniformizer (hI : sta_100) (hF : submodule_group_condition_8) (Z : RankLevelSizeBounds K W N) (int_109 : Z.EquivariantRadialContraction) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ a * exi_111 A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * coefficient_bound_of_algebraic_independence Z 0 A ⊤ := by
  have := int_109.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [coefficient_bound_of_algebraic_independence]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z int_109
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have h_finite_10 : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ exi_111 A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt h_finite_10
    simp only [exi_111]
    linarith
  have hne_106 := coefficient_bound_zero_top_nonneg Z int_109 A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < exi_111 A ⊤)
    linarith
  set R := exi_111 A (⊤ : Submodule K W) with h_loc_18331
  set G := coefficient_bound_of_algebraic_independence Z 0 A ⊤ with h_loc_7129
  set is_admissible_complex_vector : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < is_admissible_complex_vector := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / is_admissible_complex_vector) with h_arg_14563
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have h_le_3447 : η ≤ 1 := min_le_left _ _
  have h_le_6294 : η * is_admissible_complex_vector ≤ ε := by
    have : η ≤ ε / is_admissible_complex_vector := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, con_105, hμ, -, height_linear_forms_le, hdisc⟩ := hF K W N Z int_109 A htop η hη
  have h_loc_4573 : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have h_loc_16987 : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ exi_111 A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt h_loc_4573
    simp only [exi_111]
    linarith
  have hrR : exi_111 A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [h_loc_18331, exi_111]
    linarith
  have h_loc_17198 := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) height_linear_forms_le
  have h_loc_9494 : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [con_105] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have h_loc_9541 : Z.B Z.H (Z.c A₁ - Z.c A) = μ * exi_111 A A₁ := by
    rw [← con_105]
    simp only [coefficient_bound_of_algebraic_independence, zero_mul, add_zero]
  rw [h_loc_9541] at hidx
  have hx : Z.B Z.H Z.H * exi_111 A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * exi_111 A A₁) ^ 2 := by
    simp only [scaled_ball_mean_le_integral] at hdisc
    nlinarith
  have hg0 := coefficient_bound_zero_top_nonneg Z int_109 A₁
  have h_loc_11854 : G = μ * exi_111 A A₁ + coefficient_bound_of_algebraic_independence Z 0 A₁ ⊤ := by
    rw [h_loc_7129, total_degree_add_le_of_le Z A A₁, con_105]
  have key := app_100 (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (exi_111 A A₁) R G
    (coefficient_bound_of_algebraic_independence Z 0 A₁ ⊤) hη h_le_3447 ha hr1 hrR h_loc_11854 hg0 h_loc_9494 hμ hx h_loc_17198
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end finsum_over_fiber_eq_base_add_ite

theorem finsum_over_fiber_eq_base_add_ite : submodule_group_condition_2 := by
  intro hI hF K W N _ _ _ _ _ Z int_109 A a hA
  exact finsum_over_fiber_eq_base_add_ite.prime_specialization_of_uniformizer hI hF Z int_109 _ A rfl a hA

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

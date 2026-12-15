import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

private theorem house_sub_le_1 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private theorem one_le_prod_max_abs_1 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : BoundedIntegralFrame s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ log_discriminant F := by
    unfold log_discriminant
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ matrix_height_constant F := by
    unfold matrix_height_constant degree_exponential_bound
    have he := Real.one_le_exp hdisc
    have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have h_le_3117 : 4 ≤ Real.log (independence_constant F) := by
    unfold independence_constant
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith

private theorem taylor_substitution_sub {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : taylor_hom_subst s (P - Q) = taylor_hom_subst s P - taylor_hom_subst s Q := by
  simp only [taylor_hom_subst, map_sub]

private theorem taylor_subst_add {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : taylor_hom_subst s (P + Q) = taylor_hom_subst s P + taylor_hom_subst s Q := by
  simp only [taylor_hom_subst, map_add]

private theorem integral_polynomial_bound_mono {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : integral_mv_polynomial_scale_bound ℓ m η B) :
    integral_mv_polynomial_scale_bound ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB

private theorem integral_polynomial_bound_sub {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : integral_mv_polynomial_scale_bound ℓ m η B) (h' : integral_mv_polynomial_scale_bound ℓ m η' B') :
    integral_mv_polynomial_scale_bound ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact house_sub_le_1 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)

private theorem polynomial_growth_zero {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    integral_polynomial_growth_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩

private theorem polynomial_growth_bound_add {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : integral_polynomial_growth_condition ℓ k P B) (h' : integral_polynomial_growth_condition ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : integral_polynomial_growth_condition ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB

private theorem exists_iterated_growth_bound {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have h_loc_9436 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have h_loc_24386 : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have h_le_8419 : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have h_le_3902 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have analytic_geometry : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp h_loc_24386
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr

private theorem taylor_substitution_congruence (hN : number_field_polynomial_height_condition_5) (hS : bounded_taylor_congruent_replacement) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : BoundedIntegralFrame s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      polynomial_congruence a (taylor_hom_subst s Q) 0 → integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s Q) C →
      ∃ R, polynomial_congruence m (taylor_hom_subst s R) (taylor_hom_subst s Q) ∧
        integral_polynomial_growth_condition ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := one_le_prod_max_abs_1 hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, polynomial_growth_zero _ (by simp)⟩
    rw [hQ μ hμ]
    simp [taylor_hom_subst]
  | succ n ih =>
    intro a ha Q C hC hQ h_loc_15488
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', h_loc_24639, h_le_1876⟩ := hS F r a s ℓ Λ C hs hC Q hQ (integral_polynomial_bound_mono ham le_rfl h_loc_15488)
    have h_loc_14253 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.norm_embedding_le_mul_height_of_ne_zero).1 P' h_le_1876
    have hQ' : integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [taylor_substitution_sub]
      exact integral_polynomial_bound_mono le_rfl (exists_iterated_growth_bound ham hr hΛ hC) (integral_polynomial_bound_sub h_loc_15488 h_loc_14253)
    have h_loc_5463 : polynomial_congruence (a + 1) (taylor_hom_subst s (Q - P')) 0 := by
      intro μ hμ
      rw [taylor_substitution_sub, coeff_sub, h_loc_24639 μ hμ, sub_self]
      simp
    obtain ⟨R, h_loc_20263, h_loc_14013⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) h_loc_5463 hQ'
    refine ⟨R + P', fun μ hμ => ?_, polynomial_growth_bound_add h_loc_14013 h_le_1876 le_rfl (by omega) ?_⟩
    · have hc : (taylor_hom_subst s R + taylor_hom_subst s P').coeff μ
          = (taylor_hom_subst s R).coeff μ + (taylor_hom_subst s P').coeff μ := by simp
      rw [taylor_subst_add, hc, h_loc_20263 μ hμ, taylor_substitution_sub, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have h_loc_9436 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have h_exists_127 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have analytic_geometry : 0 ≤ C := by linarith
      have h_loc_9028 := mul_le_mul_of_nonneg_right (hE.trans h_exists_127) analytic_geometry
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring

private theorem fac_100 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_3902 : 0 ≤ Λ := by linarith
  have ten_101 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h_loc_17229 : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [ten_101, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr

theorem prod_max_abs_arithmetic_polynomial_condition : polynomial_conclusion_of_elimination_compat := by
  intro hN hS h_le_7064 F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := one_le_prod_max_abs_1 hs
  obtain ⟨P₀, h_arg_6843, h_arg_4976⟩ := h_le_7064 F r m s ℓ Λ B hs hB (taylor_hom_subst s P) hP
  have hQ : integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [taylor_substitution_sub]; exact h_arg_6843
  have hlo_156 : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, h_loc_20263, h_loc_14013⟩ := taylor_substitution_congruence hN hS hs m 0 (zero_add m) (P - P₀) _ hlo_156
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, polynomial_growth_bound_add h_arg_4976 h_loc_14013 (by omega) le_rfl ?_⟩
  · have hc : (taylor_hom_subst s P₀ + taylor_hom_subst s R).coeff μ
        = (taylor_hom_subst s P₀).coeff μ + (taylor_hom_subst s R).coeff μ := by simp
    rw [taylor_subst_add, hc, h_loc_20263 μ hμ, taylor_substitution_sub, coeff_sub, add_sub_cancel]
  · linarith [fac_100 (m := m) hΛ]

theorem arithmetic_polynomial_condition_holds_7 : polynomial_conclusion_of_elimination_compat := prod_max_abs_arithmetic_polynomial_condition

end w_arith.AllDegreesForm_1

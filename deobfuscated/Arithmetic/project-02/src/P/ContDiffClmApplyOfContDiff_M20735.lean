import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

namespace exists_mul_representative

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma exists_bounded_tensor_extension {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have h_loc_24386 : 0 < X := by nlinarith
    have hlt_103 : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos h_loc_24386 (by linarith))
    have h_le_3447 : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have h_loc_13417 : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h_loc_13417
    have := h _ hlt_103
    nlinarith [mul_le_mul_of_nonneg_left h_le_3447 (mul_nonneg hM hlt_103.le)]

lemma slope_cross_product_le {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (exc_101 : 0 ≤ t) (mem_base_of_mem_dvr_localizations : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have h_le_4765 : 0 ≤ r1 := exc_101.trans mem_base_of_mem_dvr_localizations
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB h_le_4765, mul_le_mul_of_nonneg_left h1 exc_101,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma slope_sum_error_bound {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (rea_104 : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB rea_104.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma block_evaluation_bound {P P0 r1 r2 R C X d1 d2 invariant_form_matrix E : ℝ} (hP0 : 0 < P0) (h_loc_18133 : P0 ≤ P) (hr1 : 1 ≤ r1)
    (rea_104 : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (local_valuation_transfer_of_variable_family : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + invariant_form_matrix)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * invariant_form_matrix ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have hlo_118 : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have h_le_7378 : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le h_loc_18133
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right h_loc_18133 hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * invariant_form_matrix := by
      rw [local_valuation_transfer_of_variable_family]; ring
    have evr_100 : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have blm_100 : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right evr_100 hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right blm_100 hCE)
    nlinarith

lemma algebraic_of_affine_coordinates (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma rel_100 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ exi_111 A B := by
  unfold exi_111; linarith [algebraic_of_affine_coordinates hf h]

lemma submodule_dimension_mono (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    exi_111 A B ≤ exi_111 A C := by
  unfold exi_111; linarith [algebraic_of_affine_coordinates hf h]

lemma submodule_projection_criterion (A B C : Submodule K W) : exi_111 A C = exi_111 A B + exi_111 B C := by
  unfold exi_111; ring

lemma exists_dimension_gap_of_le (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, exi_111 A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold exi_111; push_cast [hm]; ring

lemma coefficient_bound_additive (Z : RankLevelSizeBounds K W N) (s : ℝ) (A B C : Submodule K W) :
    coefficient_bound_of_algebraic_independence Z s A C = coefficient_bound_of_algebraic_independence Z s A B + coefficient_bound_of_algebraic_independence Z s B C := by
  simp only [coefficient_bound_of_algebraic_independence, map_sub]; ring

lemma bilinear_sub_self {Z : RankLevelSizeBounds K W N} (int_109 : Z.EquivariantRadialContraction) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [int_109.symm y x]; ring

lemma analytic_derivative_relation (Z : RankLevelSizeBounds K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * coefficient_bound_of_algebraic_independence Z s A B - b * coefficient_bound_of_algebraic_independence Z s B C := by
  simp only [coefficient_bound_of_algebraic_independence, map_sub, map_smul, Rat.smul_def]; ring

lemma rank_level_pairing_bound {Z : RankLevelSizeBounds K W N} (int_109 : Z.EquivariantRadialContraction) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = exi_111 B C) (hb : (b : ℝ) = exi_111 A B) :
    exi_111 A B * exi_111 B C * scaled_ball_mean_le_integral Z A C = (exi_111 A B + exi_111 B C) * exi_111 B C * scaled_ball_mean_le_integral Z A B +
      (exi_111 A B + exi_111 B C) * exi_111 A B * scaled_ball_mean_le_integral Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [bilinear_sub_self int_109, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : exi_111 A C = exi_111 A B + exi_111 B C := submodule_projection_criterion A B C
  simp only [scaled_ball_mean_le_integral, hc, hr, map_add, LinearMap.add_apply]
  rw [int_109.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma weighted_slope_inequality_1 (Z : RankLevelSizeBounds K W N) (int_109 : Z.EquivariantRadialContraction) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (h_loc_18478 : A ≤ A') (szp_100 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      exi_111 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ exi_111 A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * scaled_ball_mean_le_integral Z A A' ≤ 0 := by
  have hb := int_109.subgroup_interval_condition A A' h_loc_18478 szp_100
  have hd : scaled_ball_mean_le_integral Z A A' ≤ 0 := by unfold scaled_ball_mean_le_integral; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [int_109.cont_diff_and_polynomial_of_linear_generators.1, int_109.cont_diff_and_polynomial_of_linear_generators.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma con_101 (Z : RankLevelSizeBounds K W N) (int_109 : Z.EquivariantRadialContraction) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → exi_111 A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → exi_111 A A' * coefficient_bound_of_algebraic_independence Z s A A'' ≤ exi_111 A A'' * coefficient_bound_of_algebraic_independence Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * scaled_ball_mean_le_integral Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (h_loc_18478 : A ≤ A')
    (hr : exi_111 A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → exi_111 A A' * coefficient_bound_of_algebraic_independence Z s A A'' ≤ exi_111 A A'' * coefficient_bound_of_algebraic_independence Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * scaled_ball_mean_le_integral Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := int_109.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have h_lt_505 : 0 ≤ exi_111 A A' := rel_100 hf h_loc_18478
  by_cases szp_100 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      exi_111 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ exi_111 A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := weighted_slope_inequality_1 Z int_109 hs h_loc_18478 szp_100
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at szp_100
  obtain ⟨exists_preimage_of_mem_degree_zero, h_loc_11541, h_loc_885, h_ne_zero_407⟩ := szp_100
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      exi_111 A A' * Z.B Z.f (Z.c B - Z.c A) - exi_111 A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      exi_111 A A' * coefficient_bound_of_algebraic_independence Z t A B - exi_111 A B * coefficient_bound_of_algebraic_independence Z t A A' := ⟨_, fun _ _ => rfl⟩
  have coefficient_linear_map_3 : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [coefficient_bound_of_algebraic_independence]; ring
  have h_loc_12663 : 0 < e1 exists_preimage_of_mem_degree_zero := by rw [he1]; linarith
  obtain ⟨C0, analytic_geometry⟩ := int_109.bound
  obtain ⟨val_166, h_le_2314, h_loc_5678⟩ : ∃ val_166 : ℝ, 0 ≤ val_166 ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ val_166 := by
    refine ⟨max (exi_111 A A' * (C0 - Z.B Z.f (Z.c A)) + exi_111 A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := rel_100 hf h1
    have hr1 : exi_111 A B ≤ exi_111 A A' := submodule_dimension_mono hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (analytic_geometry B) (Z.B Z.f (Z.c A))) h_lt_505,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 exists_preimage_of_mem_degree_zero) / e1 exists_preimage_of_mem_degree_zero, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 exists_preimage_of_mem_degree_zero h_loc_11541 h_loc_885
    rw [coefficient_linear_map_3 t exists_preimage_of_mem_degree_zero] at this
    rw [le_div_iff₀ h_loc_12663]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have h_le_3976 : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [coefficient_linear_map_3 s B] at this; rw [coefficient_linear_map_3 (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [coefficient_linear_map_3 t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [coefficient_linear_map_3 (sSup S) B]; linarith
  have h_ne_zero_630 : 0 ≤ sSup S := hs.trans hs1
  refine exists_bounded_tensor_extension hM hδ fun η hη => ?_
  have ht : 0 < η / (val_166 + 1) := div_pos hη (by linarith)
  have h_le_6820 : η / (val_166 + 1) * val_166 ≤ η := by
    have : η / (val_166 + 1) * (val_166 + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (val_166 + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, submodule_independence, h_loc_11024⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [coefficient_linear_map_3 (sSup S) B]; rw [coefficient_linear_map_3 _ B] at h_loc_11024
    linarith [mul_le_mul_of_nonneg_left (h_loc_5678 B hB1 submodule_independence) ht.le]
  have hhi : x (sSup S) B ≤ δ := h_le_3976 B hB1 submodule_independence
  obtain ⟨n1, hn1, h_arg_11708⟩ := exists_dimension_gap_of_le hf hB1
  obtain ⟨power_growth_estimate_of_le_pow, hn2, h_arg_13414⟩ := exists_dimension_gap_of_le hf submodule_independence
  have hr1 : 1 ≤ exi_111 A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := h_arg_11708 h0
      subst hAB
      rw [hx] at h_loc_11024
      simp [coefficient_bound_of_algebraic_independence, exi_111] at h_loc_11024
      linarith
    · rw [hn1]; exact_mod_cast h0
  have rea_104 : 1 ≤ exi_111 B A' := by
    rcases Nat.eq_zero_or_pos power_growth_estimate_of_le_pow with h0 | h0
    · exfalso
      have hAB := h_arg_13414 h0
      subst hAB
      rw [hx, sub_self] at h_loc_11024
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : exi_111 A A' = exi_111 A B + exi_111 B A' := submodule_projection_criterion A B A'
  have h_loc_11979 : coefficient_bound_of_algebraic_independence Z (sSup S) A A' = coefficient_bound_of_algebraic_independence Z (sSup S) A B + coefficient_bound_of_algebraic_independence Z (sSup S) B A' :=
    coefficient_bound_additive Z _ A B A'
  have h_loc_22453 := hlo
  rw [hx, hsplit, h_loc_11979] at h_loc_22453
  have h_loc_4268 := hhi
  rw [hx, hsplit, h_loc_11979] at h_loc_4268
  have ih1 := ih (sSup S) (δ + η) h_ne_zero_630 (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := h_le_3976 B' h1 (h2.trans submodule_independence)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact slope_cross_product_le (by linarith) (rel_100 hf h1) (submodule_dimension_mono hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) h_ne_zero_630 (by linarith) B A' submodule_independence (by linarith)
    (fun B' h1 h2 => by
      have := h_le_3976 B' (hB1.trans h1) h2
      rw [hx, hsplit, h_loc_11979, coefficient_bound_additive Z _ A B B', submodule_projection_criterion A B B'] at this
      have hu1 : exi_111 B B' ≤ exi_111 B A' := submodule_dimension_mono hf h2
      exact slope_sum_error_bound (by linarith) (by linarith) (rel_100 hf h1) hu1 hδ hη.le this h_loc_22453)
  have ha : ((power_growth_estimate_of_le_pow : ℚ) : ℝ) = exi_111 B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = exi_111 A B := by rw [hn1]; push_cast; rfl
  have local_valuation_transfer_of_variable_family := rank_level_pairing_bound int_109 A B A' (power_growth_estimate_of_le_pow : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) h_ne_zero_630 ((power_growth_estimate_of_le_pow : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [analytic_derivative_relation Z A B A' (sSup S) (power_growth_estimate_of_le_pow : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (exi_111 B A' * coefficient_bound_of_algebraic_independence Z (sSup S) A B - exi_111 A B * coefficient_bound_of_algebraic_independence Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine block_evaluation_bound (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [int_109.cont_diff_and_polynomial_of_linear_generators.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 rea_104 (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact local_valuation_transfer_of_variable_family

end exists_mul_representative

theorem exists_mul_representative : submodule_group_condition := by
  intro hI K W N _ _ _ _ _ Z int_109
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z int_109
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' h_loc_18478 hr _ => ?_⟩
    have hr0 : exi_111 A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (exists_mul_representative.rel_100 int_109.fin h_loc_18478)
    have := exists_mul_representative.weighted_slope_inequality_1 Z int_109 hs h_loc_18478 (fun B h1 h2 => by
      have hB : exi_111 A B = 0 :=
        le_antisymm (hr0 ▸ exists_mul_representative.submodule_dimension_mono int_109.fin h2) (exists_mul_representative.rel_100 int_109.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, h_loc_1261⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' h_loc_18478 hr hyp =>
      exists_mul_representative.con_101 Z int_109 he hidx r C hC h_loc_1261 s δ hs hδ A A' h_loc_18478 hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

module
public import P.Positivity_M36938
public import P.ExistsUniformSiegelBound_M63948
public import P.Jump_M35996

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module PolynomialRelations_11

namespace uniform_matrix_bound_of_lift

private theorem effective_form_bound_mono {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 s P) (hs : s ≤ s') :
    Bounded_1 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem weighted_polynomial_bound_mono {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : number_field_absolute_value_condition_33.WeightedPolynomialBound s I)
    (hs : s ≤ s') : number_field_absolute_value_condition_33.WeightedPolynomialBound s' I := by
  obtain ⟨f, hf, hlo_136⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, effective_form_bound_mono (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded_1]⟩
  · obtain ⟨a, ha⟩ := hlo_136 F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem sized_mono {𝒞 : Cone} {g : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g} {s s' : ℕ} (h : 𝓗.Sized_1 s) (hs : s ≤ s') :
    𝓗.Sized_1 s' where
  deg_101 := h.deg_101.trans hs
  filtered_piece_le_homogeneous_image := ⟨fun f => effective_form_bound_mono (h.filtered_piece_le_homogeneous_image.1 f) hs, fun E => effective_form_bound_mono (h.filtered_piece_le_homogeneous_image.2.1 E) hs,
    fun a e e' c => effective_form_bound_mono (h.filtered_piece_le_homogeneous_image.2.2.1 a e e' c) hs, fun α => effective_form_bound_mono (h.filtered_piece_le_homogeneous_image.2.2.2 α) hs⟩
  generated := weighted_polynomial_bound_mono h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => effective_form_bound_mono (hb.2 k) hs⟩, hI⟩

private theorem prime_power_window_comparison {𝒞 : Cone} {g : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.Num_100 N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.Num_100 N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := log_abs_number_field_discr_nonneg_1 L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.integral_lattice_1.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.cubic_coeff_nonneg.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem pol_103 {G : ℕ → ℕ} (hG : V.EffectiveForm_1.Num_100 G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + height_margin_inequality g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.add_two_le_majorant_1 _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.apply_le_iterate_succ h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.lev_100 (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.apply_le_iterate_succ h2)
  have h_loc_18083 : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.thousand_le_majorant _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.mat_101 (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.mat_101 (i := 3) h_loc_18083 hsq
  have hN : height_margin_inequality g n ≤ G^[5] (g + n + M + d) := hG.mat_101 (i := 4) h4 (hG.up hn1 (by norm_num))
  have abv_100 : s + height_margin_inequality g n ≤ G^[6] (g + n + M + d) := hG.lev_100 (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + height_margin_inequality g n + d ≤ G^[7] (g + n + M + d) := hG.lev_100 (i := 6) abv_100 (hG.up hd (by norm_num))
  have h_loc_9582 : G (s + height_margin_inequality g n + d) ≤ G^[8] (g + n + M + d) := hG.apply_le_iterate_succ h7
  have h_loc_2751 : G s ≤ G^[4] (g + n + M + d) := hG.apply_le_iterate_succ h3
  have h_loc_102 : G (s + height_margin_inequality g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.lev_100 (i := 8) h_loc_9582 (hG.up h_loc_2751 (by norm_num))
  have hlo_156 : G (s + height_margin_inequality g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.lev_100 (i := 9) h_loc_102 (hG.up hn (by norm_num))
  exact hG.apply_le_iterate_succ hlo_156

private theorem effective_bound_of_prime_power_window (hL : equivariant_radial_contraction_condition) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.EffectiveForm_1.Num_100 G)
    (hC : field_degree_bound_condition G M₁) (hR : positivity_number_field_polynomial_condition G) (hS : positivity_number_field_polynomial_bound G) (h_arg_1425 : number_field_polynomial_criterion_3 G)
    (hP : valuation_error_control M₂ G) (hA : number_field_valuation_comparison_condition_1 G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (height_margin_inequality g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : Der_100 g M → L}
    (hy : embedded_coordinate_condition i (theta_value_at_level M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := log_abs_number_field_discr_nonneg_1 L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : Der_100 g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : embedded_coordinate_condition i (theta_value_at_level M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have bounded_field_representation_one : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (height_margin_inequality g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨h_loc_9611, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, h_loc_6413⟩ := hR g M hM (dvd_trans (by norm_num) h_loc_9611.2.2.1)
  have hRs : iterated_rank_relation s R := fun a e e' =>
    ⟨fun c => ⟨effective_form_bound_mono ((h_loc_6413 a e e').1 c).1 hs₀, ((h_loc_6413 a e e').1 c).2⟩, (h_loc_6413 a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.exists_curve_derivation_bound
  choose number_field_pair_height U hU using fun α => (hα α).2
  have hUs : ∀ α, Bounded_1 s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, number_field_pair_height α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have h_loc_18029 : (framed_cone_polynomial_condition T R U).Sized_1 (G s) := hS g M s T R U h_loc_9611 hT hRs hUs
  have h_le_5674 : (framed_cone_polynomial_condition T R U).EquivariantRadialContraction := hL g M s T R U h_loc_9611 hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := h_arg_1425 g M s T R U h_loc_9611 hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, hlo_168⟩ := hP g M s T R U h_loc_9611 hT hRs hUs (height_margin_inequality g n) hM₂ τ hτ L i y₁
    (T.index_equiv_3.symm c₀) hp₁ (by simpa using bounded_field_representation_one)
  have h_loc_11338 : (framed_cone_polynomial_condition T R U).IndexedCoordinateData b (G (s + height_margin_inequality g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (framed_cone_polynomial_condition T R U) L L' (y₁ ∘ T.index_equiv_3) x (T.index_equiv_3.symm c₀) E₀
    (sized_mono h_loc_18029 (by omega)) h_le_5674 (by omega) h_loc_11338 (prime_power_window_comparison hlo_168 (by omega))
  beta_reduce at hbelow
  unfold rooted_direction_relation at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + height_margin_inequality g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast pol_103 hG hsle
  linarith

end uniform_matrix_bound_of_lift

open uniform_matrix_bound_of_lift in
public theorem polynomial_solution_exists : uniform_matrix_bound_of_lift := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS h_arg_1425 hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (height_margin_inequality 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (height_margin_inequality 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := log_abs_number_field_discr_nonneg_1 L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (height_margin_inequality 2 n) ∣ M at hdvd
      have hD := log_abs_number_field_discr_nonneg_1 L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, height_bound_prod⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : Der_100 2 M → L :=
        (fun q : Der_100 1 M × Der_100 1 M => y q.1 * y q.2) ∘ rank_two_equiv_prod M with hY
      have hY' : embedded_coordinate_condition i (theta_value_at_level M (double_period_matrix τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [height_bound_prod c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := effective_bound_of_prime_power_window hL hG hC hR hS h_arg_1425 hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.add_two_le_majorant_1 (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.iterate_le_iterate_add_1 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := effective_bound_of_prime_power_window hL hG hC hR hS h_arg_1425 hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end w_arith.AbelianHeights_1.GradedOperatorExpansion

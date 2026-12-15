module
public import P.EmbeddingBoundOfBoundedValues_M15454

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

private lemma torsion_action_exponential_bound (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B CompatibleTorsionAction : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ CompatibleTorsionAction) (hH : B < H) {N : ℕ} (lie_103 : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (h_arg_2528 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (h_loc_19390 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp CompatibleTorsionAction * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.cone_coordinates s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.cone_coordinates s₀ t y v)‖ ≤
      Real.exp (CompatibleTorsionAction + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.cone_coordinates (s₀ / N) t y v = 𝒞.cone_coordinates s₀ t y v / (N : L') ^ 𝒞.weighted_norm_mul_le v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.cone_coordinates (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.cone_coordinates (s₀ / N) t y v)‖ ≤ Real.exp (CompatibleTorsionAction + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.cone_coordinates (s₀ / N) t y v) ≤
      finrank ℚ L' * (CompatibleTorsionAction + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have h_le_2196 : 0 ≤ H + B := by linarith
  have h_loc_20506 : (0 : ℝ) < N := by exact_mod_cast lie_103
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have height_linear_forms_le : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := h_loc_19390 (φ.comp (algebraMap L L'))
    exact norm_le_exp_of_log_le (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.cone_coordinates s₀ t y v)‖ ≤ Real.exp (CompatibleTorsionAction + (H + B) * 𝒞.weighted_norm_mul_le v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.cone_coordinates, Sum.elim_inl, Cone.weighted_norm_mul_le, Nat.cast_one, mul_one]
      exact (height_linear_forms_le φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.cone_coordinates, Sum.elim_inr, Cone.weighted_norm_mul_le, map_mul, map_pow, norm_mul,
        norm_pow]
      have hle_111 : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := height_linear_forms_le φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp CompatibleTorsionAction * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp CompatibleTorsionAction *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp CompatibleTorsionAction * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (CompatibleTorsionAction + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have height_ratio_le : ∀ v, 𝒞.cone_coordinates (s₀ / N) t y v =
      𝒞.cone_coordinates s₀ t y v / (N : L') ^ 𝒞.weighted_norm_mul_le v := by
    rintro (a | j)
    · simp only [Cone.cone_coordinates, Sum.elim_inl, Cone.weighted_norm_mul_le, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.cone_coordinates, Sum.elim_inr, Cone.weighted_norm_mul_le, map_div₀, map_natCast, div_pow]
      ring
  have h_le_5760 : ∀ v, Real.exp (H * 𝒞.weighted_norm_mul_le v) ≤ (N : ℝ) ^ 𝒞.weighted_norm_mul_le v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have h_loc_9838 : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.cone_coordinates s₀ t y v)‖ ≤ Real.exp (CompatibleTorsionAction + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := weighted_norm_le_one_add_sum 𝒞 v
    nlinarith
  have h_loc_12703 : ∀ v, IsIntegral ℤ (𝒞.cone_coordinates s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.cone_coordinates, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.cone_coordinates] using h_arg_2528 j
  refine ⟨h_loc_12703, h_loc_9838, height_ratio_le, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := h_loc_19390 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [height_ratio_le]
    simp only [Cone.cone_coordinates, Sum.elim_inl, Cone.weighted_norm_mul_le, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      exp_le_norm_of_le_log (by linarith) ha
    rw [le_div_iff₀ h_loc_20506]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [height_ratio_le, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.cone_coordinates s₀ t y v)‖ ≤ Real.exp (CompatibleTorsionAction + (H + B) * 𝒞.weighted_norm_mul_le v) := hxt φ v
      _ = Real.exp (CompatibleTorsionAction + B * 𝒞.weighted_norm_mul_le v) * Real.exp (H * 𝒞.weighted_norm_mul_le v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (CompatibleTorsionAction + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.weighted_norm_mul_le v := by
          gcongr
          · exact weighted_norm_le_one_add_sum 𝒞 v
          · exact h_le_5760 v
  · rw [height_ratio_le, div_eq_mul_inv]
    have h_le_5243 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp h_loc_20506]
      exact hN2
    have h_le_2168 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast lie_103)
    have hW := weighted_norm_le_one_add_sum 𝒞 v
    have h1 := log_height_le_of_embeddings (h_loc_12703 v)
      (by positivity : (0 : ℝ) ≤ CompatibleTorsionAction + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (h_loc_9838 · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.weighted_norm_mul_le v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := log_height_nat_cast_le_finrank_mul_log_2 (K := L') N lie_103.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left h_le_5243 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.cone_coordinates s₀ t y v * ((N : L') ^ 𝒞.weighted_norm_mul_le v)⁻¹)
        ≤ logHeight₁ (𝒞.cone_coordinates s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.weighted_norm_mul_le v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma log_height_one_pair {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma exponential_scale_bound_1 {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu exists_nonvanishing_differentiable_multiplier : ℝ} (hB' : 0 ≤ B') (h_le_7456 : B' < H')
    {N : ℕ} (lie_103 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (h_loc_19390 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (h_le_3400 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (h_mem_481 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (exists_nonvanishing_differentiable_multiplier * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ exists_nonvanishing_differentiable_multiplier * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|exists_nonvanishing_differentiable_multiplier| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |exists_nonvanishing_differentiable_multiplier| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have h_loc_20506 : (N : L') ≠ 0 := by exact_mod_cast lie_103.ne'
  have h_loc_19003 : (0 : ℝ) < N := by exact_mod_cast lie_103
  have h_le_5243 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp h_loc_19003]; exact hN2
  set G : L' := (N : L') / s' with hG
  have hne_106 : G ≠ 0 := div_ne_zero h_loc_20506 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have height_linear_forms_le : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := h_loc_19390 φ
    rw [hnorm, div_le_iff₀ h_loc_19003]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := norm_le_exp_of_log_le (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have hei_109 : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := h_loc_19390 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ h_loc_19003]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := exp_le_norm_of_le_log (by linarith) h1
  obtain ⟨A, hA1, hA2, complex_derivative_eq⟩ := h_mem_481 (fun f => u f / G) (B' + 1) (fun φ => by simpa using hei_109 φ)
    (fun φ f => (height_linear_forms_le φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_nat_cast_le_finrank_mul_log_2 N lie_103.ne').trans (mul_le_mul_of_nonneg_left h_le_5243 hn)
  have finite_family_of_valuation_bound : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine log_height_le_of_embeddings (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := h_loc_19390 φ
    exact norm_le_exp_of_log_le (h2 f)
  have h_le_2194 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (finite_family_of_valuation_bound f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, hne_106, ?_, fun φ => ⟨hei_109 φ, height_linear_forms_le φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : exists_nonvanishing_differentiable_multiplier * (B' + 1 + 1) ≤ |exists_nonvanishing_differentiable_multiplier| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [log_height_one_pair]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := h_loc_19390 φ₀
    have h_ne_zero_599 : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul h_ne_zero_599
    have h_le_8395 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (finite_family_of_valuation_bound f) (h_le_3400 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN h_le_8395
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [log_height_one_pair]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => h_le_2194 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have h_loc_24386 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ exists_nonvanishing_differentiable_multiplier * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := complex_derivative_eq f
      _ ≤ |exists_nonvanishing_differentiable_multiplier| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_loc_24386
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

theorem dedekind_integrality_criterion_1 : number_field_prime_ideal_condition := by
  intro h_arg_8272 hBS h_mem_481 h_loc_3728 h_le_4780 𝒞 g d K a₀ α
  obtain ⟨CP, h_le_822⟩ := h_arg_8272 d
  obtain ⟨finite_size_condition_1, hCB⟩ := hBS d 𝒞.θ
  obtain ⟨h_arg_11724, h_loc_219⟩ := hBS d 𝒞.Φ
  obtain ⟨exists_nonvanishing_differentiable_multiplier, h_loc_21661⟩ := h_mem_481 d g 𝒞.Φ
  obtain ⟨intermediate_field_matrix_condition_8, intermediate_field_matrix_2⟩ := h_loc_3728 𝒞
  obtain ⟨lie_filtration_condition, hCD⟩ := h_le_4780 𝒞 d
  obtain ⟨P, h_loc_20177⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = |finite_size_condition_1| := ⟨_, rfl⟩
  obtain ⟨B', h_arg_2380⟩ : ∃ B' : ℝ, B' = |h_arg_11724| := ⟨_, rfl⟩
  obtain ⟨Z, h_arg_7554⟩ : ∃ Z : ℝ, Z = |exists_nonvanishing_differentiable_multiplier| := ⟨_, rfl⟩
  obtain ⟨CompatibleTorsionAction, h_arg_13297⟩ : ∃ CompatibleTorsionAction : ℝ, CompatibleTorsionAction = |intermediate_field_matrix_condition_8| := ⟨_, rfl⟩
  obtain ⟨singleton_height_bound_iff, h_arg_7658⟩ : ∃ singleton_height_bound_iff : ℝ, singleton_height_bound_iff = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, h_arg_1200⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨sigma_mem_subring, h_arg_11079⟩ : ∃ sigma_mem_subring : ℝ, sigma_mem_subring = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨degree_index, h_arg_5625⟩ : ∃ degree_index : ℕ, degree_index = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨BoundedCoefficientFamily, h_arg_5978⟩ : ∃ BoundedCoefficientFamily : ℝ, BoundedCoefficientFamily = CompatibleTorsionAction + B * singleton_height_bound_iff := ⟨_, rfl⟩
  obtain ⟨ExtendedAuxiliaryPolynomialBounds, h_arg_4605⟩ : ∃ ExtendedAuxiliaryPolynomialBounds : ℝ, ExtendedAuxiliaryPolynomialBounds = Real.log (sigma_mem_subring + 1) + BoundedCoefficientFamily * degree_index := ⟨_, rfl⟩
  obtain ⟨Δ, h_loc_24320⟩ : ∃ Δ : ℝ, Δ = d * (|K| + |lie_filtration_condition|) := ⟨_, rfl⟩
  obtain ⟨C₁, h_arg_8239⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, h_arg_14468⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := h_loc_20177 ▸ abs_nonneg _
  have hB0 : 0 ≤ B := h_arg_4920 ▸ abs_nonneg _
  have h_le_288 : 0 ≤ B' := h_arg_2380 ▸ abs_nonneg _
  have h_diff : 0 ≤ Z := h_arg_7554 ▸ abs_nonneg _
  have h_le_5310 : 0 ≤ CompatibleTorsionAction := h_arg_13297 ▸ abs_nonneg _
  have polynomial_condition_6 : 1 ≤ singleton_height_bound_iff := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [h_arg_7658]; linarith
  have matrix_comparison_of_local_data : 0 ≤ k := h_arg_1200 ▸ Nat.cast_nonneg _
  have h_le_6375 : 0 ≤ sigma_mem_subring :=
    h_arg_11079 ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_7773 : 0 ≤ BoundedCoefficientFamily := by rw [h_arg_5978]; positivity
  have h_le_7265 : 0 ≤ ExtendedAuxiliaryPolynomialBounds := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ sigma_mem_subring + 1 by linarith)
    rw [h_arg_4605]; positivity
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_ne_zero_829 : 0 ≤ Δ := by rw [h_loc_24320]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [h_arg_8239]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) matrix_comparison_of_local_data
      positivity
    rw [h_arg_14468]; linarith
  obtain ⟨C, h_loc_13171⟩ : ∃ C : ℝ, C = (P + 1) + (BoundedCoefficientFamily + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (BoundedCoefficientFamily + singleton_height_bound_iff + 2 * singleton_height_bound_iff * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + ExtendedAuxiliaryPolynomialBounds) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have h_mem_1674 : 0 ≤ Z * (B' + 2) := by positivity
  have h_le_452 : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have h_le_4505 : 0 ≤ 2 * singleton_height_bound_iff * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have det_ne_zero_1 : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have h_le_8601 : P + 1 ≤ C ∧ BoundedCoefficientFamily + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ BoundedCoefficientFamily + singleton_height_bound_iff + 2 * singleton_height_bound_iff * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + ExtendedAuxiliaryPolynomialBounds ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have h_le_1863 : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have h_le_5613 : 0 ≤ C₂ := by linarith only [hC₂, h_le_288]
    rw [h_loc_13171]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, h_le_288, h_mem_1674, h_le_452, h_le_1863, h_le_5613, h_le_4505, det_ne_zero_1, h_le_7773, h_le_7265, polynomial_condition_6, matrix_comparison_of_local_data]
  obtain ⟨h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_loc_1433, h_arg_8059, h_le_7729, hCA⟩ := h_le_8601
  have h_le_5985 : CP ≤ P := h_loc_20177 ▸ le_abs_self CP
  have h_le_691 : finite_size_condition_1 ≤ B := h_arg_4920 ▸ le_abs_self finite_size_condition_1
  have h_le_4451 : h_arg_11724 ≤ B' := h_arg_2380 ▸ le_abs_self h_arg_11724
  have h_le_1287 : intermediate_field_matrix_condition_8 ≤ CompatibleTorsionAction := h_arg_13297 ▸ le_abs_self intermediate_field_matrix_condition_8
  have h_loc_6860 : CompatibleTorsionAction + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = BoundedCoefficientFamily := by rw [h_arg_5978, h_arg_7658]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ t y hlo_168
  obtain ⟨exists_weighted_homogeneous_monic_relation, hgen, hrel, -, exc_101, ⟨f₀, hf₀⟩, hdisc⟩ := hlo_168
  have h_loc_14128 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have h_loc_15575 : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have h_loc_22502 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  have h_loc_16021 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, h_arg_14208⟩ : ∃ T : ℝ, T = number_field_family_height t + 1 := ⟨_, rfl⟩
  rw [← h_arg_14208]
  rw [← h_arg_14208] at hdisc
  have pol_110 : 1 ≤ T := by linarith only [h_loc_16021, h_arg_14208]
  have h_loc_19600 : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [h_arg_14208, number_field_family_height]
    field_simp
  obtain ⟨h_le_2137, hDL, h_loc_19812⟩ := discriminant_height_estimate exists_weighted_homogeneous_monic_relation pol_110 h_loc_19600 hdisc (hCD L L' exists_weighted_homogeneous_monic_relation t y hgen hrel)
  rw [← h_loc_24320] at hDL h_loc_19812
  have h_loc_705 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_le_2137
  have h_le_3945 : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right h_loc_705 (by linarith only [pol_110] : (0 : ℝ) ≤ T)
    linarith only [this, h_loc_19600, h_loc_14128]
  have h_le_1308 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have h_le_5432 : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, h_arg_11003⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have h_le_3195 : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left pol_110 (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [h_arg_11003]; linarith only [this]
  have h_le_6846 : P + B + 2 ≤ H := hC₁.trans h_le_3195
  have h_ne_zero_173 : 0 ≤ H := by linarith only [h_le_6846, hP0, hB0]
  have h_le_3864 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [h_arg_8239]; linarith only [this]
  have h_le_5506 : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [h_arg_8239]; linarith only [this]
  have h_loc_527 : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right h_le_5985 (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, pol_110]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_le_3864 (by linarith only [pol_110])
      _ = H := h_arg_11003.symm
  have h_loc_5787 : finite_size_condition_1 * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, h_le_1308]
    calc finite_size_condition_1 * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_le_691 h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [h_le_3945, hDL, pol_110]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_le_5506 (by linarith only [pol_110])
      _ = H := h_arg_11003.symm
  obtain ⟨N, lie_103, hN1, hN2⟩ := exists_nat_between_exp h_ne_zero_173
  have h_loc_4797 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr lie_103.ne'
  obtain ⟨θ, h_loc_10461, h_le_5931, h_loc_6551, h_loc_7856⟩ := h_le_822 L h_le_2137 H (h_loc_527 _ h_le_1308 hDL)
  obtain ⟨θ', h_arg_12024, h_lt_1207, h_arg_697, h_arg_11790⟩ := h_le_822 L' exists_weighted_homogeneous_monic_relation H (h_loc_527 _ h_le_5432 h_loc_19812)
  have h_lt_164 : CP < H := by linarith only [h_le_5985, h_le_6846, hB0]
  obtain ⟨h_arg_7599, analytic_polynomial_condition_of_reduction, h_arg_5576, h_arg_5244⟩ := embedding_separation_bound θ h_loc_10461 h_lt_164 h_le_5931 h_loc_6551 h_loc_7856 lie_103 hN1 hN2
  obtain ⟨h_arg_5794, h_arg_6798, h_arg_4880, h_arg_2250⟩ :=
    embedding_separation_bound θ' h_arg_12024 h_lt_164 h_lt_1207 h_arg_697 h_arg_11790 lie_103 hN1 hN2
  have htne : t ≠ 0 := fun h => exc_101 (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, h_loc_19390⟩ := hCB L h_le_2137 t htne H h_loc_5787
  obtain ⟨h_arg_2528, hy⟩ := intermediate_field_matrix_2 L L' t y hrel
  have h_loc_4733 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := h_loc_19390 φ
    exact ⟨a, by linarith only [h1, h_le_691], fun a' => (h2 a').trans (by linarith only [h_le_691])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp CompatibleTorsionAction * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_le_1287)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have h_lt_921 : B < H := by linarith only [h_le_6846, hP0]
  obtain ⟨h_arg_4118, h_arg_8864, -, hxb, hxh⟩ :=
    torsion_action_exponential_bound 𝒞 t y hB0 h_le_5310 h_lt_921 lie_103 hN1 hN2 hint (h_arg_2528 s₀ hint) h_loc_4733 hy'
  rw [h_loc_6860] at hxb
  rw [← h_arg_7658] at hxh
  have h_loc_1298 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr lie_103.ne'
  obtain ⟨u, h_arg_9824⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.cone_coordinates (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.cone_coordinates s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.cone_coordinates (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [eval_scaled_coordinates, map_div₀, map_natCast, div_pow]
    field_simp
  have valuation_polynomial_data : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.cone_coordinates (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp ExtendedAuxiliaryPolynomialBounds := fun φ f => by
    have := norm_aeval_cone_le 𝒞 φ _ h_le_7773 (hxb φ).2 f
    rwa [← h_arg_11079, ← h_arg_5625, ← h_arg_4605] at this
  obtain ⟨h_arg_3384, h_arg_14065⟩ := auxiliary_polynomial_integral_bound 𝒞 _ _ lie_103 h_ne_zero_173 h_le_7265 hN2 h_arg_4118 hW valuation_polynomial_data
  rw [← h_arg_1200] at h_arg_3384 h_arg_14065
  have h_le_3400 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + ExtendedAuxiliaryPolynomialBounds) := by
    rw [h_arg_9824]; exact h_arg_3384
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ h_loc_4797)
  have h_ne_zero_268 : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [h_arg_9824, eval_scaled_coordinates, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have h_le_573 : 0 ≤ k * (H + 1) + ExtendedAuxiliaryPolynomialBounds := by positivity
  have h_le_7722 : logHeight u ≤ d * ((C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) * T) := by
    have h2 : k * (H + 1) + ExtendedAuxiliaryPolynomialBounds ≤ (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left pol_110 matrix_comparison_of_local_data
      have a2 : ExtendedAuxiliaryPolynomialBounds * 1 ≤ ExtendedAuxiliaryPolynomialBounds * T := mul_le_mul_of_nonneg_left pol_110 h_le_7265
      rw [h_arg_11003]; linarith only [a1, a2]
    rw [h_arg_9824]
    exact h_arg_14065.trans (mul_le_mul h_loc_22502 h2 h_le_573 has_matrix_derivative_at_ratio)
  obtain ⟨H', h_arg_2277⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have h_le_1277 : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left pol_110 (show 0 ≤ C₂ by linarith only [hC₂, h_le_288])
    rw [h_arg_2277]; linarith only [this]
  have measure_consistency : 0 ≤ H' := by linarith only [h_le_1277, hC₂, h_le_288]
  have h_loc_22022 : h_arg_11724 * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, h_le_5432]
    have combine_arithmetic_bounds : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) * T := by linarith only [h_le_7722, h_loc_19812, pol_110]
    calc h_arg_11724 * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_le_4451 h0
      _ ≤ B' * ((d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) * T) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_le_288
      _ = (B' * (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) ≤ C₂ := by rw [h_arg_14468]; linarith only [h_le_288]
          exact mul_le_mul_of_nonneg_right this (by linarith only [pol_110])
      _ = H' := h_arg_2277.symm
  obtain ⟨s', hs', hint', h_arg_10068⟩ := h_loc_219 L' exists_weighted_homogeneous_monic_relation u h_ne_zero_268 H' h_loc_22022
  have h_loc_1062 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := h_arg_10068 φ
    exact ⟨f, by linarith only [h1, h_le_4451], fun f' => (h2 f').trans (by linarith only [h_le_4451])⟩
  have h_lt_677 : B' < H' := by linarith only [h_le_1277, hC₂]
  obtain ⟨N', h_loc_17238, h_loc_11316, h_loc_19457⟩ := exists_nat_between_exp measure_consistency
  obtain ⟨G, A, hG, hsum, hω, hA, h_loc_23757, h_loc_8034⟩ :=
    exponential_scale_bound_1 g u hs' h_le_288 h_lt_677 h_loc_17238 h_loc_11316 h_loc_19457 hint' h_loc_1062 h_le_3400 (h_loc_21661 L' exists_weighted_homogeneous_monic_relation)
  rw [← h_arg_7554] at hA h_loc_8034
  have h_loc_14969 : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have h_loc_6802 : (0 : ℝ) < finrank ℚ L := by linarith only [h_loc_14128]
  have h_loc_4006 : (0 : ℝ) < finrank ℚ L' := by linarith only [h_loc_15575]
  have h_le_7289 : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left pol_110 (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_loc_1433 (by linarith only [pol_110])
    rw [h_arg_11003]; linarith only [a1, a2, h_le_5985]
  subst h_arg_9824
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨h_arg_5794, h_arg_7599, div_ne_zero hs₀ h_loc_4797, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (h_arg_6798 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0])) (h_arg_4880 φ ψ h)
  · exact fun φ => (analytic_polynomial_condition_of_reduction φ).trans (Real.exp_le_exp.mpr (by
      linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0])) (h_arg_5576 φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, wed_100⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0])) ha⟩,
      fun v => (wed_100 v).trans (Real.exp_le_exp.mpr (by
          linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, wed_100⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0])) hf⟩,
      fun f => (wed_100 f).trans (Real.exp_le_exp.mpr (by
          linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [h_arg_8062, h_arg_6494, h_arg_9221, h_arg_4749, h_le_5985, h_le_7773, hB0]))
  · exact h_loc_14969 h_le_7289 h_loc_4006 h_arg_2250
  · exact h_loc_14969 h_le_7289 h_loc_6802 h_arg_5244
  · intro v
    rw [log_height_one_pair]
    refine h_loc_14969 ?_ h_loc_4006 (hxh v)
    have a1 : (BoundedCoefficientFamily + singleton_height_bound_iff) * 1 ≤ (BoundedCoefficientFamily + singleton_height_bound_iff) * T :=
      mul_le_mul_of_nonneg_left pol_110 (by linarith only [h_le_7773, polynomial_condition_6])
    have a2 : (BoundedCoefficientFamily + singleton_height_bound_iff + 2 * singleton_height_bound_iff * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_arg_8059 (by linarith only [pol_110])
    rw [h_arg_11003]; linarith only [a1, a2, h_arg_5978]
  · refine h_loc_14969 ?_ h_loc_4006 h_loc_23757
    have a1 : (B' + 1 + 2 * k + ExtendedAuxiliaryPolynomialBounds) * 1 ≤ (B' + 1 + 2 * k + ExtendedAuxiliaryPolynomialBounds) * T :=
      mul_le_mul_of_nonneg_left pol_110 (by linarith only [h_le_288, matrix_comparison_of_local_data, h_le_7265])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + ExtendedAuxiliaryPolynomialBounds) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_le_7729 (by linarith only [pol_110])
    rw [h_arg_11003, h_arg_2277]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have evr_100 : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [h_le_288]) pol_110)
        (by positivity)
    have blm_100 : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [h_le_288]) pol_110)
        (by positivity)
    have def_100 : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg h_ne_zero_829 (by linarith only [pol_110])
      exact le_mul_of_one_le_left this h_loc_15575
    have combine_arithmetic_bounds : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [h_arg_2277]; linarith only [evr_100, blm_100, def_100, h_loc_19812]
    refine h_loc_14969 (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ h_loc_4006 ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [pol_110])
    · calc _ ≤ _ := h_loc_8034 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_diff
        _ = _ := by ring

end w_arith.AbelianHeights_1

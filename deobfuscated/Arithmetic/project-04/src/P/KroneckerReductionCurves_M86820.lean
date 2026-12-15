module
public import P.ExistsExtensionOfComplexEmbedding_M96549
public import P.KroneckerReductionExtension_M52198
public import P.ValuationSumMulPowLeOne_M67034
public import P.KroneckerReductionCurve_M87176
public import P.PrescribedFactorComparison_M38674
public import P.ModularDiscriminantSmul_M92674
public import P.KroneckerReductionWeierstrass_M18317
public import P.KroneckerReductionCurvePair_M92237

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma local_factors_of_smul_eq (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : PrescribedLocalFactors g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
    have twisted_real_part_cosine_bound := congrArg Complex.re h0
    simp at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
    have hc : g 1 0 = 0 := by
      rcases has_fderiv_at_im_of_has_deriv_at with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using twisted_real_part_cosine_bound
    have dif_105 := g.2
    rw [Matrix.det_fin_two] at dif_105
    simp [hc, hd] at dif_105
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma prescribed_local_factors_mul {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : PrescribedLocalFactors X τ σ)
    (hY : PrescribedLocalFactors Y σ ρ) : PrescribedLocalFactors (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma conjugate_matrix_action (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : PrescribedLocalFactors A τ τ) : PrescribedLocalFactors (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  prescribed_local_factors_mul (prescribed_local_factors_mul (local_factors_of_smul_eq g⁻¹ (inv_smul_smul g τ)) h) (local_factors_of_smul_eq g rfl)

private lemma prescribed_local_factors_smul {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : PrescribedLocalFactors X τ σ) {k : ℤ}
    (hk : 0 < k) : PrescribedLocalFactors (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_eq_one_of_order_zero {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : finite_place_order v x = 0) : v.valuation F x = 1 := by
  unfold finite_place_order at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma finite_place_order_nonneg_1 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ finite_place_order v x := by
  unfold finite_place_order
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma finite_place_order_over_base {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : finite_place_order q x = 0) :
    finite_place_order w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold finite_place_order
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, valuation_eq_one_of_order_zero hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma exists_prime_above_1 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma valuation_power_cofinality {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, finite_place_order q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have wed_100 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [finite_place_order, wed_100], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, wed_100]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem kronecker_reduction_curves (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, is_period_pair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_le_1312 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p)
    (h_loc_12444 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv_1 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv_1 (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv_1 (W i) ≠ 0 ∧ jInv_1 (W i) ≠ 1728 ∧ finite_place_order q (jInv_1 (W i)) = 0 ∧ finite_place_order q (jInv_1 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (h_loc_12924 : ∃ i, jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_loc_8965 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    local_weierstrass_bound_1 p A N ρ (algebraMap K L (jInv_1 (W 0))) (algebraMap K L (jInv_1 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with h_arg_8071
  have hlo_200 : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div hlo_200]; exact h_loc_12444.le)
  have h_ne_zero_999 : ψ.det ≠ 0 := hψ ▸ ht
  have h_mem_2158 : ∀ i, (jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728) →
      (jInv_1 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv_1 (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have h_loc_11162 : ∀ i, ¬ (jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728) →
      jInv_1 (W i) ≠ 0 ∧ jInv_1 (W i) ≠ 1728 ∧ finite_place_order q (jInv_1 (W i)) = 0 ∧
        finite_place_order q (jInv_1 (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ finite_place_order w (algebraMap K L (jInv_1 (W i))) := fun i => by
    by_cases hi : jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728
    · refine finite_place_order_nonneg_1 ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (finite_place_order_over_base q w hw (h_loc_11162 i hi).2.2.1).ge
  have hFs : ∀ i, (jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ PrescribedLocalFactors A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    kronecker_reduction_weierstrass hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      h_mem_945 mul_map_div_of_fixed q hq w hw (h_mem_2158 i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ finite_place_order w ρ := by
    have h_loc_441 : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have h_mem_2153 : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → is_matrix_lift ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ h_le_5730 h_mem_1582
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have h_loc_24386 : X₀ ≠ 0 := by
        rintro rfl
        have := h_le_5730.1
        simp at this
      have hmem : ∀ X ∈ S, is_matrix_lift ψ X ∧ PrescribedLocalFactors X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨val_151, h_le_8571⟩ := Finset.mem_Icc.1 hk
        refine ⟨h_mem_1582 k val_151 (h_loc_441 k h_le_8571), prescribed_local_factors_smul h_le_5730 (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', h_loc_6550⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h_loc_6550, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact h_loc_24386 h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact h_le_1312 (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have h_loc_13287 : ∀ s g : Fin 2, s ≠ g → (jInv_1 (W s) = 0 ∨ jInv_1 (W s) = 1728) →
        ¬ (jInv_1 (W g) = 0 ∨ jInv_1 (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ finite_place_order w ρ := by
      intro s g hsg hs hg
      have hgen := h_loc_11162 g hg
      obtain ⟨As, hAs, h_arg_1649, h_arg_12623⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, h_loc_24636, hζ, commute_adjoin_of_commute_pow⟩ := exists_extension_of_complex_embedding hT ι p l hl
      obtain ⟨w', hw'⟩ := exists_prime_above_1 (M := Mf) w
      obtain ⟨ϖ, hϖ, h_loc_18114⟩ := valuation_power_cofinality q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, h_arg_5608, degree_budget, h_loc_8553⟩ := kronecker_reduction_extension hT ι l hl h_mem_945 ιM h_loc_24636
        (fun τ₀ A hA h => (commute_adjoin_of_commute_pow τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (jInv_1 (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have h_lt_474 : w'.valuation Mf (algebraMap L Mf (algebraMap K L (jInv_1 (W g))) - j₀) < 1 := by
        have h2 := h_loc_8553.trans_lt h_loc_18114
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have h_mem_1544 : q.valuation K (jInv_1 (W g)) ≤ 1 :=
        (valuation_eq_one_of_order_zero hgen.1 hgen.2.2.1).le
      obtain ⟨g', h_loc_4019⟩ := torsion_reduction_of_kronecker hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl h_mem_945 mul_map_div_of_fixed
        ιM h_loc_24636 hζ (fun τ₀ A hA h => (commute_adjoin_of_commute_pow τ₀ A hA h).2) q hq w hw w' hw' h_mem_1544 τ₁ A₁ hA₁ h_arg_5608 j₀ degree_budget
        h_lt_474
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have h_loc_9400 := conjugate_matrix_action g' h_arg_5608
      have scaled_initial_size_lt : ιM j₀ = modular_discriminant (g' • τ₁) := by rw [modular_discriminant_smul, degree_budget]
      obtain ⟨characters_agree_on_domain, h_loc_20630, h_arg_7908, h_loc_20260⟩ := kronecker_reduction_curve hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ h_loc_9400 j₀ scaled_initial_size_lt h_lt_474 h_loc_4019
      obtain ⟨τ₀, h_arg_7574, h_arg_11814⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          PrescribedLocalFactors (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else characters_agree_on_domain, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, h_arg_7574]
          exact ⟨hAs, h_arg_1649, h_arg_12623⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, h_arg_11814]
          exact ⟨h_loc_20630, h_arg_7908, h_loc_20260⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases h_loc_8965 with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have h_loc_12037 : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have h_loc_9924 : W s = W g := (h_loc_12037 s).trans (h_loc_12037 g).symm
          exact hg (h_loc_9924 ▸ hs)
      obtain ⟨X₀, h_le_5730, h_mem_1582⟩ := prescribed_factor_comparison hT p l hl h_loc_12444 (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ h_ne_zero_999 (Or.inl hint')
      have h_loc_8945 : PrescribedLocalFactors (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [h_arg_11814]; exact h_loc_9400
      have h_loc_939 : ιM j₀ = modular_discriminant (τ₀ g) := by rw [h_arg_11814]; exact scaled_initial_size_lt
      have h_loc_8904 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (weierstrass_point_coordinate k p (W g) (e g v)) - x) < 1 := by
        rw [h_arg_11814]; exact h_loc_4019
      exact kronecker_reduction_curve_pair hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_1312 l hl h_mem_945 mul_map_div_of_fixed ιM
        h_loc_24636 hζ commute_adjoin_of_commute_pow q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ h_arg_7574 _ hA₂ h_loc_8945 j₀ h_loc_939 h_loc_8904 X₀ h_le_5730 K₀
        (fun k val_151 h_le_8571 => h_mem_1582 k val_151 (h_loc_441 k h_le_8571)) hgen h_loc_8553
    by_cases h0 : jInv_1 (W 0) = 0 ∨ jInv_1 (W 0) = 1728 <;>
      by_cases h1 : jInv_1 (W 1) = 0 ∨ jInv_1 (W 1) = 1728
    ·
      exfalso
      obtain ⟨exists_preimage_of_mem_degree_zero, h_ne_zero_861, h_arg_13451, h_arg_3688⟩ := hFs 0 h0
      obtain ⟨A1, hA1, h_arg_1633, h_arg_3540⟩ := hFs 1 h1
      obtain ⟨X₀, h_le_5730, h_mem_1582⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → is_matrix_lift ψ ((k : ℤ) • X₀) := by
        rcases h_loc_8965 with h | ⟨-, h_arg_7225, -, a, c, J, h_mem_479, hJt, h_loc_16021, h_loc_2800⟩
        · exact prescribed_factor_comparison hT p l hl h_loc_12444 (τ 0) (τ 1) exists_preimage_of_mem_degree_zero A1 h_ne_zero_861 hA1 h_arg_13451 h_arg_1633 ψ h_ne_zero_999
            (Or.inl (by rw [h_arg_3688, h_arg_3540]; exact h))
        · exact prescribed_factor_comparison hT p l hl h_loc_12444 (τ 0) (τ 1) exists_preimage_of_mem_degree_zero exists_preimage_of_mem_degree_zero h_ne_zero_861 h_ne_zero_861 h_arg_13451 (h_arg_7225 ▸ h_arg_13451) ψ h_ne_zero_999
            (Or.inr ⟨h_arg_7225, rfl, a, c, J, h_mem_479, hJt, h_loc_16021, by rw [h_arg_3688]; exact h_loc_2800⟩)
      exact h_mem_2153 X₀ h_le_5730 h_mem_1582
    · exact h_loc_13287 0 1 (by decide) h0 h1
    · exact h_loc_13287 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := h_loc_12924
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold local_weierstrass_bound_1 local_invariant_bound_1
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ finite_place_order w ρ := key

end Corollaries_1

module
public import P.ExistsExtensionOfComplexEmbedding_M96549
public import P.KroneckerReductionExtension_M52198
public import P.ValuationSumMulPowLeOne_M67034
public import P.KroneckerReductionCurve_M87176
public import P.PrescribedFactorComparison_M38674
public import P.KroneckerReductionPair_M50190
public import P.KroneckerReductionCurves_M86820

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

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_lt_one_of_order_one {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : finite_place_order v x = 1) : v.valuation F x < 1 := by
  unfold finite_place_order at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma valuation_eq_one_of_order_zero {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : finite_place_order v x = 0) : v.valuation F x = 1 := by
  unfold finite_place_order at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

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
private lemma kronecker_reduction_large_prime (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (h_loc_24636 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    (commute_adjoin_of_commute_pow : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → PrescribedLocalFactors A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_discriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : finite_place_order q ϖ = 1) (h_irred : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : jInv_1 W ≠ 0 ∧ jInv_1 W ≠ 1728 ∧ finite_place_order q (jInv_1 W) = 0 ∧ finite_place_order q (jInv_1 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (h_arg_9401 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_le_602 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_arg_9401.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ PrescribedLocalFactors A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_arg_9401 ∧ ιM j₀ = modular_discriminant τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (jInv_1 W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀ ∧
        w'.valuation M (algebraMap L M (weierstrass_point_coordinate k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, h_loc_20386, degree_budget, nonvanishing_on_closed_ball_of_frequently⟩ := kronecker_reduction_extension hT ι l hl h_mem_945 ιM h_loc_24636
    (fun τ₀ A h₁ h₂ => (commute_adjoin_of_commute_pow τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (jInv_1 W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have h_loc_8553 : w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (jInv_1 W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans nonvanishing_on_closed_ball_of_frequently).trans_lt h_irred)
  have h_mem_1544 : q.valuation K (jInv_1 W) ≤ 1 := (valuation_eq_one_of_order_zero hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := torsion_reduction_of_kronecker hT ι p W e he τ hτ hΔ l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ
    (fun τ₀ A h₁ h₂ => (commute_adjoin_of_commute_pow τ₀ A h₁ h₂).2) q hq w hw w' hw' h_mem_1544 τ₀ A hA h_loc_20386 j₀ degree_budget h_loc_8553
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = modular_discriminant (g • τ₀) := degree_budget.trans ((hT.fiber_card_prod_le_card_fin.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', h_arg_2354, h_arg_2167, h_arg_7062⟩ := kronecker_reduction_curve hT ι p hp W e he τ hτ hΔ l hl
    h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 q hq w hw w' hw' hj σ hσ h_arg_9401 h_le_602 (g • τ₀) _ hA₁ (conjugate_matrix_action g h_loc_20386) j₀ hj₁ h_loc_8553 hg
  exact ⟨g • τ₀, A', j₀, h_arg_2354, h_arg_2167, h_arg_7062, hj₁, nonvanishing_on_closed_ball_of_frequently, hg⟩

private lemma reduction_ne_scalar {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have hei_103 : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have hlo_156 : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have h_loc_19828 : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have h_loc_5274 : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hei_103
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hlo_156
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [h_loc_19828, h_loc_5274, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := h_loc_20386
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have twisted_real_part_cosine_bound : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have has_fderiv_at_im_of_has_deriv_at : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have eventually_det_norm_controls_sum : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * twisted_real_part_cosine_bound + ((a : ℝ) - d - 2 * c * τ₀.re) * eventually_det_norm_controls_sum
  have h_le_3096 : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have h_le_3934 : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have h_loc_18474 : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have h_loc_24916 : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast mul_map_div_of_fixed
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have matrix_comparison_of_local_data : u ^ 2 + 4 * b' * c' = 0 := by
    rw [h_loc_18474] at h_le_3096 h_le_3934
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [h_loc_18474, matrix_comparison_of_local_data, mul_zero]
  have hc0 : c = 0 := by
    have h0 : (-4 * (c : ℝ) ^ 2 * τ₀.im ^ 2) = 0 := by rw [← hD, hD0, Int.cast_zero]
    have : (c : ℝ) = 0 := by
      have hy2 : τ₀.im ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      have : (c : ℝ) ^ 2 = 0 := by
        have := mul_eq_zero.1 h0
        rcases this with h | h
        · have := mul_eq_zero.1 h
          rcases this with h | h
          · norm_num at h
          · exact h
        · exact absurd h hy2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact_mod_cast this
  have h_loc_24840 : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at eventually_det_norm_controls_sum; push_cast at eventually_det_norm_controls_sum; linarith
    exact_mod_cast this
  have analytic_polynomial_condition_of_special_linear : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, h_loc_24840] at twisted_real_part_cosine_bound; push_cast at twisted_real_part_cosine_bound; linarith
    exact_mod_cast this
  rw [hc0, analytic_polynomial_condition_of_special_linear, h_loc_24840] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem kronecker_reduction_for_large_primes (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) (h_loc_12444 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : jInv_1 W ≠ 0 ∧ jInv_1 W ≠ 1728 ∧ finite_place_order q (jInv_1 W) = 0 ∧ finite_place_order q (jInv_1 W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, h_arg_9146, h_loc_12112, ιM, h_loc_24636, hζ, commute_adjoin_of_commute_pow⟩ := exists_extension_of_complex_embedding hT ι p l hl
  obtain ⟨w', hw'⟩ := exists_prime_above_1 (M := Mf) w
  obtain ⟨ϖ, hϖ, h_irred⟩ := valuation_power_cofinality q w hw w' hw'
  obtain ⟨τ₀, A', j₀, dif_105, h_loc_3012, is_unit_of_matrix_base_change, -⟩ := kronecker_reduction_large_prime hT ι p hp W hΔ e he τ hτ l hl
    h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ commute_adjoin_of_commute_pow q hq w hw w' hw' ϖ hϖ h_irred hj σ hσ M hM
  have mat_106 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have h_loc_3647 : 3 * l < p := by exact_mod_cast h_loc_12444.trans_le mat_106
  have h_loc_7923 : 4 * l < p ^ 2 := by nlinarith
  exact reduction_ne_scalar hl h_loc_7923 dif_105 h_loc_3012 s (is_unit_of_matrix_base_change.trans hs)

open Classical in
theorem kronecker_reduction_curve_pair_1 (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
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
    (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_loc_8965 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    local_weierstrass_bound_1 p A N ρ (algebraMap K L (jInv_1 (W 0))) (algebraMap K L (jInv_1 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, jInv_1 (W i) = 0 ∨ jInv_1 (W i) = 1728
  · exact kronecker_reduction_curves hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_1312 l hl
      h_mem_945 mul_map_div_of_fixed h_loc_12444 q hq hj w hw hs σ hσ M hM h_loc_8965
  have hgen : ∀ i, jInv_1 (W i) ≠ 0 ∧ jInv_1 (W i) ≠ 1728 ∧ finite_place_order q (jInv_1 (W i)) = 0 ∧
      finite_place_order q (jInv_1 (W i) - 1728) = 0 := by
    intro i
    have hi : jInv_1 (W i) ≠ 0 ∧ jInv_1 (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, h_arg_9146, h_loc_12112, ιM, h_loc_24636, hζ, commute_adjoin_of_commute_pow⟩ := exists_extension_of_complex_embedding hT ι p l hl
  obtain ⟨w', hw'⟩ := exists_prime_above_1 (M := Mf) w
  obtain ⟨ϖ, hϖ, h_irred⟩ := valuation_power_cofinality q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have h_loc_4271 : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      finite_place_order w ρ := by
    rcases h_loc_8965 with h | ⟨hW, h_loc_487, hx, a, c, J, h_mem_479, h_arg_14698, h_loc_16021, h_mem_999⟩
    · have h_mem_328 := fun i => kronecker_reduction_large_prime hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ commute_adjoin_of_commute_pow q hq w hw w' hw' ϖ hϖ h_irred (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ dif_105 h_loc_3012 is_unit_of_matrix_base_change degree_budget nonvanishing_on_closed_ball_of_frequently hmt using h_mem_328
      obtain ⟨X₀, h_le_5730, h_mem_1582⟩ := prescribed_factor_comparison hT p l hl h_loc_12444 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (dif_105 0) (dif_105 1) (h_loc_3012 0) (h_loc_3012 1) ψ (hψ ▸ ht) (Or.inl (by rw [is_unit_of_matrix_base_change 0, is_unit_of_matrix_base_change 1]; exact h))
      exact kronecker_reduction_pair hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_1312 l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ commute_adjoin_of_commute_pow
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' dif_105 h_loc_3012 j₀ degree_budget nonvanishing_on_closed_ball_of_frequently hmt X₀ h_le_5730 _
        (fun k val_151 hk => h_mem_1582 k val_151 (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, dif_105, h_loc_3012, is_unit_of_matrix_base_change, degree_budget, nonvanishing_on_closed_ball_of_frequently, hmt⟩ := kronecker_reduction_large_prime hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ commute_adjoin_of_commute_pow q hq w hw w' hw' ϖ hϖ h_irred (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, h_le_5730, h_mem_1582⟩ := prescribed_factor_comparison hT p l hl h_loc_12444 τ₀ τ₀ A' A' dif_105 dif_105 h_loc_3012 h_loc_3012 ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, h_mem_479, h_arg_14698, h_loc_16021, by rw [is_unit_of_matrix_base_change]; exact h_mem_999⟩)
      have hwv : ∀ (k : Fin 3) v, weierstrass_point_coordinate k p (W 1) (e 1 v) = weierstrass_point_coordinate k p (W 0) (e 0 v) := by
        intro k v
        simp only [weierstrass_point_coordinate, ← hx v, hW]
      refine kronecker_reduction_pair hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_1312 l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ commute_adjoin_of_commute_pow
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => dif_105) (fun _ => h_loc_3012)
        (fun _ => j₀) (fun _ => degree_budget) ?_ ?_ X₀ h_le_5730 _ (fun k val_151 hk => h_mem_1582 k val_151 (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨nonvanishing_on_closed_ball_of_frequently, ?_⟩
        simpa only [hW] using nonvanishing_on_closed_ball_of_frequently
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v wed_100 => ?_⟩
        rw [hwv]
        exact hmt k v wed_100
  unfold local_weierstrass_bound_1 local_invariant_bound_1
  rw [finite_place_order_over_base q w hw (hgen 0).2.2.1, finite_place_order_over_base q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert h_loc_4271 using 1
  ring

end Corollaries_1

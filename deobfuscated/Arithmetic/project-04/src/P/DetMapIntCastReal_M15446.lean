module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
public import P.ValuationEvalLePow_M49128
public import P.ModularValueUnitBound_M52688
public import P.ExistsSlLiftOfTraceZero_M55047
public import P.ModularMatrixExpansion_M40770
public import P.ModularPolynomialLocalCondition_M11697
public import P.MapEvalModularDiscriminant_M97077
public import P.MonicPolynomialValuationBound_M50173

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma map_int_cast_mul_2 {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma map_modular_one {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma map_sl_inv_mul_and_mul_inv {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← map_int_cast_mul_2, ← map_int_cast_mul_2, inv_mul_cancel, mul_inv_cancel, map_modular_one]
  exact ⟨rfl, rfl⟩

private lemma det_map_int_cast_real {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma sl_smul_eq_real_map_smul (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma dist_modular_smul_1 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [sl_smul_eq_real_map_smul γ x, sl_smul_eq_real_map_smul γ y]
  exact dist_smul _ _ _

private lemma analytic_at_of_im_pos {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def integral_bivariate_subring {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma mem_valuation_polynomials_iff {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ integral_bivariate_subring v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma valuation_translated_coeff {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ integral_bivariate_subring v := fun a ha =>
    mem_valuation_polynomials_iff.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ integral_bivariate_subring v := fun k =>
    Subring.add_mem _ (mem_valuation_polynomials_iff.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      integral_bivariate_subring v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact mem_valuation_polynomials_iff.1 hmem e

end Helpers

theorem fourier_family_valuation_bound {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ K)
    (h_loc_6545 : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (trace_bound_of_entry_bounds : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (degree_budget : modular_discriminant τ₀ ∈ K) (hj₁ : modular_discriminant τ₁ ∈ K) (h0 : modular_discriminant τ₁ ≠ 0)
    (h1728 : modular_discriminant τ₁ ≠ 1728) (hu : v' ⟨_, degree_budget⟩ = 1) (hu' : v' (⟨_, degree_budget⟩ - 1728) = 1)
    (h_loc_7967 : ∀ k a, modular_torsion_coordinate k p a τ₀ ∈ K) (h_loc_16821 : ∀ k a, modular_torsion_coordinate k p a τ₁ ∈ K)
    (h_loc_4019 : ∀ a, a ≠ 0 → v' (⟨_, h_loc_16821 0 (S.mulVec a)⟩ - ⟨_, h_loc_7967 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (h_loc_8553 : v' (⟨_, hj₁⟩ - ⟨_, degree_budget⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_loc_1282 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h_mem_374 : modular_torsion_coordinate_invariance := prime_residue_properties.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := exists_sl_lift_of_trace_zero hp' ψ S hS trace_bound_of_entry_bounds
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    modular_value_unit_bound hp' K v' hcyc h_loc_6545 τ₀ degree_budget hu hu' h_loc_7967 (N * s.card)
  have h_le_3771 : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [map_int_cast_mul_2, map_int_cast_mul_2, hδ, mul_one, (map_sl_inv_mul_and_mul_inv γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₂ (δ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1 := by
    intro δ
    obtain ⟨B, φ, h, hφ⟩ := he₁ (γ⁻¹ * δ)
    refine ⟨B, φ, ?_, hφ⟩
    have e : (fun z => T₂ (δ • z)) = fun z => T₁ ((γ⁻¹ * δ) • z) :=
      funext fun z => by simp [hT₂, mul_smul]
    rw [e]
    exact h
  have hv₂ : ∀ δ : SL(2, ℤ), (∀ δ' : SL(2, ℤ), δ'.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ' • (γ • τ₀) ≠ δ • (γ • τ₀)) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (δ • (γ • τ₀)) ≤ ε → ‖T₂ z‖ ≤ C * ε ^ (N * s.card) := by
    intro δ hδ
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' h_loc_15879 heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [map_int_cast_mul_2, map_int_cast_mul_2, h_loc_15879, mul_one, (map_sl_inv_mul_and_mul_inv γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], dist_modular_smul_1]
    exact hz
  obtain ⟨h_arg_11406, h_arg_4325⟩ := hu₁ τ₀ fun a _ => ⟨h_loc_7967 0 a, h_loc_7967 0 a, by simp⟩
  have h_loc_11455 : ∀ a, modular_torsion_coordinate 0 p a (γ⁻¹ • τ₁) = modular_torsion_coordinate 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← h_mem_374 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨h_arg_9785, h_arg_9170⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(h_loc_11455 a).symm ▸ h_loc_16821 0 (S.mulVec a), h_loc_7967 0 a, ?_⟩
    have e : (⟨modular_torsion_coordinate 0 p a (γ⁻¹ • τ₁), (h_loc_11455 a).symm ▸ h_loc_16821 0 (S.mulVec a)⟩ : K) =
        ⟨_, h_loc_16821 0 (S.mulVec a)⟩ := Subtype.ext (h_loc_11455 a)
    rw [e]
    exact h_loc_4019 a ha
  have hs' : ∀ X ∈ s, is_matrix_lift ψ X ∧ PrescribedLocalFactors X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, h_monic_31, hQi, h_loc_1754, h_arg_13483, ⟨k₀, hk₀⟩, h_irred_35⟩ :=
    modular_matrix_expansion hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have h_ne_zero_266 : modular_discriminant τ₀ ≠ 0 := fun h => by
    have e : (⟨_, degree_budget⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have h_ne_134 : modular_discriminant τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, degree_budget⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, degree_budget⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    valuation_translated_coeff v' _ hu.le (Q.coeff i) (hQi i) m
  have hei_109 : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, degree_budget⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact modular_polynomial_local_condition (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, degree_budget⟩) rfl
      (modular_discriminant_smul γ τ₀).symm ⟨h_ne_zero_266, h_ne_134⟩ ⟨by rwa [modular_discriminant_smul], by rwa [modular_discriminant_smul]⟩ _ (h_loc_1754 i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := h_irred_35 k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have dif_105 : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, det_map_int_cast_real, det_map_int_cast_real, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.filtration_transport_of_isometry ψ g 1 τ₀ (h • w) hψ).2, ← (hR.filtration_transport_of_isometry ψ' 1 h τ₀ w dif_105).1, hψ',
        ← mul_assoc, (map_sl_inv_mul_and_mul_inv h).2, one_mul]
    have h_loc_24996 : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, h_loc_11950⟩ := hle ψ' dif_105
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (analytic_at_of_im_pos (f := fun w => T₁ ((γ⁻¹ * h) • w)) (h_le_3771 _) τ₁)
    rw [h_loc_24996]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact h_loc_11950.trans le_self_add
  have h_cont_1 : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (analytic_at_of_im_pos (h_le_3771 γ⁻¹) τ₁).continuousAt
  have h_loc_3531 : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_le_7456
  have h_lt_122 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul h_cont_1
  have h_loc_14374 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * H' z :=
    h_loc_1282.mono fun z hz => by
      simp only [h_le_7456]
      rw [hk₀, hz]
      ring
  have h_mem_22 : H' τ₁ ∈ K := by
    simp only [h_le_7456, h_loc_3531]
    exact mul_mem (mul_mem hHK h_arg_11406) h_arg_9785
  obtain ⟨height_ratio_le, scaled_root_bound⟩ := map_eval_modular_discriminant Q h_monic_31 F h_arg_13483 τ₀ τ₁ ⟨_, degree_budget⟩ ⟨_, hj₁⟩
    rfl rfl h0 h1728 e hF
  have h_loc_4271 := monic_polynomial_valuation_bound v' Q h_monic_31 ⟨_, degree_budget⟩ ⟨_, degree_budget⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε congruent_one_pow (by rw [sub_self, map_zero]; exact zero_le) h_loc_8553 hint hei_109
    height_ratio_le _ (scaled_root_bound k₀ H' h_lt_122 h_loc_14374 h_mem_22)
  have hyv : (⟨H' τ₁, h_mem_22⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, h_arg_11406⟩ * ⟨_, h_arg_9785⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [h_le_7456, h_loc_3531])
  rw [hyv, map_mul, map_mul, h_arg_4325, h_arg_9170, mul_one, mul_one] at h_loc_4271
  refine h_loc_4271.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end Corollaries_1.SubspaceDegree

module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
public import P.ValuationEvalLePow_M49128
public import P.ExistsSlLiftOfTraceZero_M55047
public import P.ModularMatrixExpansion_M40770
public import P.MapEvalModularDiscriminant_M97077
public import P.MonicPolynomialValuationBound_M50173
import P.CombinedArithmeticConditions_M53852

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open AbcStatement_1 IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma det_sl_reduction (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma reduce_mul (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma sl_reduction_mul_inv (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← reduce_mul, mul_inv_cancel]
  simp

private lemma sl_reduction_mul_vec_inv (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, sl_reduction_mul_inv, Matrix.one_mulVec]

private lemma modular_reduction_mul_vec_ne_zero (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := sl_reduction_mul_vec_inv g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma std_add_char_one_is_primitive_root :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have ten_101 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma cyclotomic_subring_subset_of_primitive_root {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ prime_complex_subring p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one std_add_char_one_is_primitive_root.pow_eq_one
  have hle : prime_complex_subring p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma compatible_reduction_lift_specialization {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, det_sl_reduction, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, det_sl_reduction, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.filtration_transport_of_isometry ψ g h τ (h • z) hψ).2]
  have e := (hR.filtration_transport_of_isometry _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, sl_reduction_mul_inv, Matrix.one_mul] at e

end Helpers

theorem galois_weierstrass_reduction {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : WeierstrassLevelStructure L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : prime_lies_over w'' w) (h_le_5332 : finite_place_order w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (jInv_1 W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (ring_hom_ext_of_surjective_mod : extends_prime_valuation κ w'' K hK v')
    (h_loc_367 : complex_subfield_parameter_condition K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (trace_bound_of_entry_bounds : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (h_loc_6163 : P.τ = γ₀ • τ₀) (degree_budget : modular_discriminant τ₀ ∈ K) (hj₁ : modular_discriminant τ₁ ∈ K)
    (h0 : modular_discriminant τ₁ ≠ 0) (h1728 : modular_discriminant τ₁ ≠ 1728)
    (h_loc_7967 : ∀ k a, modular_torsion_coordinate k p a τ₀ ∈ K) (h_loc_16821 : ∀ k a, modular_torsion_coordinate k p a τ₁ ∈ K)
    (h_loc_4019 : ∀ k a, a ≠ 0 → v' (⟨_, h_loc_16821 k (S.mulVec a)⟩ - ⟨_, h_loc_7967 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (h_loc_12510 : v' (⟨_, degree_budget⟩ - (c : K)) ≤ ε)
    (h_loc_16396 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_loc_1282 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, h_mem_374, h_le_3977, -, analytic_compatibility_1, h_loc_8291, -⟩ := prime_residue_properties
  obtain ⟨h_mem_1851, h_mem_1090, -, blo_104, -, -⟩ := combined_arithmetic_conditions
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := cyclotomic_subring_subset_of_primitive_root hζ K hK
  obtain ⟨g, hg⟩ := weierstrass_valuation_of_discriminant_ne_zero h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 valuation_condition_holds h_mem_1851 blo_104
    dedekind_field_condition_holds number_field_condition_holds_2 hΔ hp' hζ P hwv h_le_5332 hc hjc K hK v' ring_hom_ext_of_surjective_mod h_loc_367
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : modular_point_valuation_condition κ w'' p (ternary_index c) τ₀ (upper_half_plane_point c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (modular_reduction_mul_vec_ne_zero γ₀ ha)
    have e₁ : modular_torsion_coordinate (ternary_index c) p a τ₀ =
        modular_torsion_coordinate (ternary_index c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [h_loc_6163, h_mem_374]
    have e₂ : modular_torsion_coordinate (ternary_index c) p a (g₁ • upper_half_plane_point c) =
        modular_torsion_coordinate (ternary_index c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • upper_half_plane_point c) := by
      rw [← h_mem_374 (ternary_index c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : modular_torsion_coordinate (ternary_index c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : modular_torsion_coordinate (ternary_index c) p a (g₁ • upper_half_plane_point c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, h_arg_8590, s, hscard, hs⟩ := exists_sl_lift_of_trace_zero hp' ψ S hS trace_bound_of_entry_bounds
  have hm₁ : modular_point_valuation_condition κ w'' p (ternary_index c) τ₁ (upper_half_plane_point c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← h_arg_8590]; exact sl_reduction_mul_vec_inv γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : modular_torsion_coordinate (ternary_index c) p (S.mulVec a) ((γ * g₁) • upper_half_plane_point c) =
        modular_torsion_coordinate (ternary_index c) p a (g₁ • upper_half_plane_point c) := by
      rw [← h_arg_8590, mul_smul, h_mem_374]
    have hk₂ : modular_torsion_coordinate (ternary_index c) p (S.mulVec a) ((γ * g₁) • upper_half_plane_point c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨h_loc_16821 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, h_loc_7967 (ternary_index c) a⟩ : K)]
    exact Valuation.map_add_lt _ (h_loc_4019 _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, h_arg_9380, hu₁⟩ := primitive_root_finite_place_estimate h_mem_374 h_le_3977 h_loc_8291
    valuation_polynomial_property_holds blo_104 number_field_condition_holds_2 hp' hζ hwv h_le_5332 hc K hK v' ring_hom_ext_of_surjective_mod h_loc_367 hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, h_arg_3172, hu₂⟩ := primitive_root_finite_place_estimate h_mem_374 h_le_3977 h_loc_8291
    valuation_polynomial_property_holds blo_104 number_field_condition_holds_2 hp' hζ hwv h_le_5332 hc K hK v' ring_hom_ext_of_surjective_mod h_loc_367 hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, is_matrix_lift ψ X ∧
      PrescribedLocalFactors X (g₁ • upper_half_plane_point c) ((γ * g₁) • upper_half_plane_point c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, h_loc_3012⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact h_loc_3012 _, hneg⟩
  obtain ⟨Q, ιF, _, F, h_monic_31, hQi, h_loc_1754, h_loc_16921, ⟨k₀, hk₀⟩, h_irred_35⟩ :=
    modular_matrix_expansion hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := h_irred_35 i
    obtain ⟨ψ', hψ', h_iff_37⟩ := compatible_reduction_lift_specialization hR hψ g' h'
    obtain ⟨B, φ, parabolic_lie_automorphism_exp_of_nilpotent_ad, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 parabolic_lie_automorphism_exp_of_nilpotent_ad.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, h_iff_37, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨height_ratio_le, scaled_root_bound⟩ :=
    map_eval_modular_discriminant Q h_monic_31 F h_loc_16921 τ₀ τ₁ ⟨_, degree_budget⟩ ⟨_, hj₁⟩ rfl rfl h0 h1728 e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_le_7456
  obtain ⟨B, φ, parabolic_lie_automorphism_exp_of_nilpotent_ad, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 parabolic_lie_automorphism_exp_of_nilpotent_ad.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have h_lt_122 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have h_loc_24653 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * H' z := by
    filter_upwards [h_loc_1282] with z hz
    rw [hk₀, hz, h_le_7456]
    ring
  have h_mem_22 : H' τ₁ ∈ K := by
    simp only [h_le_7456, ofComplex_apply]
    exact mul_mem (mul_mem hHK h_arg_9380) h_arg_3172
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have h_lt_368 : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have h_loc_3439 : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have h_loc_4271 := monic_polynomial_valuation_bound v' Q h_monic_31 (c : K) ⟨_, degree_budget⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) h_lt_368 ε hε congruent_one_pow h_loc_12510 h_loc_16396
    (fun i d => valuation_coeff_translate_le_one v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => modular_translate_distance_bound h_mem_1090 blo_104 hc (Q.coeff i) g₁ (γ * g₁) _ (h_loc_1754 i) d hd)
    height_ratio_le _ (scaled_root_bound k₀ H' h_lt_122 h_loc_24653 h_mem_22)
  have com_102 : v' ⟨H' τ₁, h_mem_22⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, h_mem_22⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, h_arg_9380⟩ * ⟨T₂ τ₁, h_arg_3172⟩ := by
      ext
      simp [h_le_7456, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← com_102]
  refine h_loc_4271.trans (NNReal.rpow_le_rpow_of_exponent_ge hε congruent_one_pow ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast h_lt_368) h_loc_3439
  push_cast at h3 ⊢
  linarith

end Corollaries_1.SubspaceDegree

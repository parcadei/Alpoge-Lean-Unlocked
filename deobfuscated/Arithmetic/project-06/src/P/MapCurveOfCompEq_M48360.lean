module
public import P.TorsionCongruenceTransport_M91382
public import P.GaloisCompatibilityOfCurveMap_M94491
public import P.MemRangeOfFixedAutomorphisms_M41587
public import P.EmbeddingMemAlgebraicClosure_M63585
public import P.ExistsPointHomOfLatticeMap_M77296
public import P.TripleIndices_M38574
public import P.ModularTorsionCoordinate_M25666
public import P.FirstPeriodNeZero_M41056
public import P.ExistsCommonDenominatorLatticeHoms_M95332
public import P.LatticeHomConjugationOfFixedGenerator_M77971
public import P.QuadraticPeriodEndomorphismBound_M19085
public import P.PeriodEndomorphismConstraint_M10344
public import P.UniformizationEndomorphismRelation_M98443
public import P.InverseFixesEmbedding_M63807
public import P.PeriodSumEqOfLatticeEq_M27313
public import P.ScalarTowerDimensionComparison_M72412
public import P.GaloisCompatibilityOfCurveMap_M05166
public import P.PrimeLeOfIntegralJ_M59082

@[expose] public section

namespace Corollaries_1

open Module

private theorem map_curve_of_comp_eq {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem inverse_fixes_embedding {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem j_invariant_map {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    jInv_1 (W.map f) = f (jInv_1 W) := by
  simp only [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem curve_pair_bound_of_sharp_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3)
    (hS : prime_bound_of_scalar_torsion_action) (h_loc_4848 : marked_residue_condition_1) (blo_104 : modular_value_eq_discriminant) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (h_loc_16619 : 144 * 480 * finrank ℚ F + 1 < p) (hcong : embedded_tuple_valuation_approximation W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : is_period_pair (W₁.map σ) L₁)
    (hL₂ : is_period_pair (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ root_relation_subgroup L₁ L₂) (hα0 : α ≠ 0)
    (commute_adjoin_of_commute_pow : ¬ complex_curve_condition W₁ σ) : weierstrass_curve_relation W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, h_loc_1216, h_loc_7827, ht, h_mem_330⟩ :=
    quadratic_basis_of_complex_multiplication (exists_noninteger_root_relation hL₁ commute_adjoin_of_commute_pow)
  have h_mem_2007 : ∀ β ∈ root_relation_subgroup L₁ L₂, β * ω ∈ root_relation_subgroup L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (h_loc_1216 z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := exists_torsion_bases hU hF W₁ W₂ hΔ₁ h_loc_5479 σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ root_relation_subgroup L₁ L₂, τ β ∈ root_relation_subgroup L₁ L₂ := fun τ hτ β hβ ↦
    lattice_map_galois_stable (τ := τ) hF (map_curve_of_comp_eq W₁ hτ) (map_curve_of_comp_eq W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ h_loc_7827
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - h_loc_7827
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, lie_103, h_loc_12721⟩ := exists_common_denominator_lattice_homs h_mem_330 hα hα0
  have scaled_root_bound : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = u * β := fun τ hτ h_loc_23833 ↦
    lattice_hom_conjugation_of_fixed_generator hα hα0 lie_103 h_loc_12721 τ h_loc_23833 (hH τ hτ)
      (hH τ.symm (inverse_fixes_embedding hτ))
  obtain ⟨h_arg_3200, h_arg_14026⟩ := exists_point_hom_of_lattice_map hF hL₁ hL₁ h_loc_1216
  have hN := quadratic_period_endomorphism_bound hF hL₁ he₁ h_loc_7827 ht h_mem_330 h_arg_14026
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ root_relation_subgroup L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (weierstrass_uniformization_point _ L₁ z) = weierstrass_uniformization_point _ L₂ (β * z)) →
        ∃ a b : ZMod p, torsion_map_matrix e₁ e₂ Ψ = a • 1 + b • torsion_map_matrix e₁ e₁ h_arg_3200
  ·
    have hp3 : 3 ≤ p := by omega
    have standard_coordinate_data : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = β := by
      intro τ hτ h_loc_23833
      obtain ⟨u, hu, huH⟩ := scaled_root_bound τ hτ h_loc_23833
      exact period_endomorphism_constraint hF hL₁ hL₂ hp3 he₁ he₂ h_loc_1216 h_arg_14026 hA τ
        (map_curve_of_comp_eq W₁ hτ) (map_curve_of_comp_eq W₂ hτ) (hc τ _ _ hτ) h_loc_23833 hα hα0 hu huH
    obtain ⟨x, hx, hx0, h_loc_23767⟩ := lattice_hom_module_of_complex_multiplication σ h_loc_7827 ht h_mem_2007 hα hα0 hH hω standard_coordinate_data
    have halg : IsAlgebraic ℚ x :=
      parameter_algebraicity_of_szpiro hU hF F W₁ W₂ σ x hΔ₁ h_loc_5479 ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (mem_range_of_fixed_automorphisms σ halg h_loc_23767)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, h_loc_21656, hX⟩ := hA
    have h_loc_2303 : IsAlgebraic ℚ α :=
      parameter_algebraicity_of_szpiro hU hF F W₁ W₂ σ α hΔ₁ h_loc_5479 ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ h_loc_23833
      obtain ⟨u, hu, huH⟩ := scaled_root_bound τ hτ h_loc_23833
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, h_finite_71, h_arg_11586, h_loc_20373, h_loc_16475, h_loc_12658⟩ := scalar_tower_dimension_comparison σ h_loc_7827 h_loc_2303 h12
    have : NumberField K := @NumberField.mk _ _ inferInstance h_finite_71
    let f : F →+* K := σ.codRestrict K h_loc_20373
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, h_loc_20373 x⟩
      have h_loc_23833 : τ ω = ω := hK ⟨ω, h_loc_16475⟩
      have h_exists_163 : τ α = α := hK ⟨α, h_loc_12658⟩
      obtain ⟨u, -, huH⟩ := scaled_root_bound τ hτ h_loc_23833
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (h_exists_163.trans (one_mul α).symm))
      exact ⟨hτ, h_loc_23833, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have h_loc_2541 : scalar_galois_action_on_torsion_1 (W₁.map f) p :=
      weierstrass_bound_of_szpiro hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, h_loc_23833, h_loc_3988⟩ := hfix τ hK
        exact uniformization_endomorphism_relation hF hL₁ hL₂ he₁ he₂ h_loc_1216 h_arg_14026 hN hβ₁ h_loc_21656 hX τ h
          (map_curve_of_comp_eq W₂ hτ) (hc τ _ _ hτ) h_loc_23833 (h_loc_3988 β₁ hβ₁)
    have h_ne_zero_1092 : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (jInv_1 (W₁.map f)) := by
      rw [j_invariant_map]
      exact (integral_j_of_period_condition_failure h_loc_4848 blo_104 W₁ σ hL₁ commute_adjoin_of_commute_pow).map f.toIntAlgHom
    have hle := prime_le_of_integral_j hS (W₁.map f) h_ne_zero_1092 hp hj h_loc_2541
    omega

end Corollaries_1

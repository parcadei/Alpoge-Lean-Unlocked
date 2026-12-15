module

public import P.PolynomialFactorizationOfPrimeRing_M29338

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

private lemma weighted_power_product_eq {k : Type} [Field k] (𝒮 : SmoothHomogeneousPresentation k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.constant_zero) ^ 𝒮.rank * ((t : k) ^ 𝒮.degree_growth_parameter_bound) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.zero_value) ^ p * ((t : k) ^ 𝒮.vanishing_1) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.weighted_norm_mul_le p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, SmoothHomogeneousPresentation.weighted_norm_mul_le]
  congr 1
  push_cast
  ring

theorem polynomial_degree_property_6 : polynomial_relation_condition_37 := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.approximate_translations_of_small_range.injective p
  obtain ⟨δ₀, h_arg_4253, h_arg_12422, hδ₀, hfr, exists_mvpolynomial_of_bivariate⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.generator_indices_eq ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.jacobian_coord_is_unit f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', prime_measure_eq_3, com_102, h_loc_17562⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.approximate_translations_of_small_range 𝒜.augmented_atlas_filtration
    (𝒜.unit_action t).toRootTranslationMorphism_1 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v wed_100 => by rw [(𝒜.unit_action t).polynomial_identity_12 d v wed_100, hunit]) hϖ
  have exi_115 := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.approximate_translations_of_small_range 𝒜.gen.approximate_translations_of_small_range (𝒜.unit_action t).toRootTranslationMorphism_1
    𝒜.gen.binary_polynomial_map_1 𝒜.gen.binary_polynomial_map_1 _ _ _ _ (𝒜.gen.univariate_coordinate_grading f) δ₀ (h_arg_4253 f) (h_arg_12422 f) δ' ϖ l.1 l.2
    𝒜.gen.one_condition_of_char_two (𝒜.unit_action t).compatible hδ₀ (hfr f) prime_measure_eq_3 h_loc_17562
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.polynomial_ring_eq (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.unit_action t).auxiliary_polynomial_8 : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.unit_action t).map_additive_coeffs
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.polynomial_ring_eq (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.unit_action t).map_coord]
    · simp [com_102 _ (𝒜.map_frame_mem_one f i), 𝒜.gen.base_eq_coord_red, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from exists_mvpolynomial_of_bivariate l f, exi_115, (𝒜.unit_action t).coefficient_identity_1,
    𝒜.gen.base_eq_coord_red, (𝒜.unit_action t).map_coord,
    (𝒜.unit_action t).smul_on_grade _ _ (𝒮.reduced_jacobian_mem_grade f), map_smul,
    Algebra.smul_def, ← weighted_power_product_eq]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end w_arith.AbelianHeights_1.valuation_level_condition

module

public import P.PolynomialFactorizationOfPrimeRing_M29338

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : SmoothHomogeneousPresentation k}
  (𝒜 : PolynomialReconstructionConditions 𝒮)

private theorem local_polynomial_representation_bound (hu : polynomial_reduction_hypothesis) (wed_100 : polynomial_bound_hypothesis)
    {a : 𝒜.Index} {has_bounded_polynomial_representation : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).frame_polynomial_frobenius_condition p has_bounded_polynomial_representation)
    (hP : 𝒜.gen.frame_polynomial_frobenius_condition p P) (l : 𝒮.DiscreteScaleBounds) (f : 𝒮.Frame) :
    map (𝒜.res a).map_additive_coeffs (has_bounded_polynomial_representation l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).map_additive_coeffs.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.approximate_translations_of_small_range.injective p
  obtain ⟨h_arg_1963, h_arg_4253, ϖ, h_ne_zero_1125, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.approximate_translations_of_small_range.base.comp (𝒜.res a).onBase =
      (𝒜.res a).map_additive_coeffs.comp (𝒜.loc a).approximate_translations_of_small_range.base :=
    RingHom.ext (𝒜.res a).toRootTranslationMorphism.root_translation_base
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).map_additive_coeffs (has_bounded_polynomial_representation l f)) 1 hP (𝒜.jacobian_coord_is_unit f)
    fun δ h_loc_19683 hδ h_irred => ?_, C_1, one_mul]
  have := wed_100 p 𝒮.dim 𝒮.order 𝒮.trace_congruence_successor_bound 𝒮.rank 𝒮.AnalyticLocalSection (𝒜.loc a).polynomial_ring_eq (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.polynomial_ring_eq 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.CommonFormallyEtaleHypersurfaceChart
    𝒮.Coord (𝒜.loc a).approximate_translations_of_small_range 𝒜.gen.approximate_translations_of_small_range (𝒜.res a).toRootTranslationMorphism_1 (𝒜.loc a).binary_polynomial_map_1 𝒜.gen.binary_polynomial_map_1 1 1
    _ _ ((𝒜.loc a).univariate_coordinate_grading f) h_arg_1963 (h_arg_4253 f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) h_loc_19683 l.1 l.2
    𝒜.gen.one_condition_of_char_two (𝒜.res a).compatible h_ne_zero_1125 (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (h_irred.exi_108 (𝒜.res a).toRootTranslationMorphism)
  simp only [(𝒜.res a).on_base_algebra_map, (𝒜.res a).coefficient_identity_1, (𝒜.loc a).base_eq_coord_red,
    (𝒜.res a).map_coord, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem number_field_height_estimate_1 : number_field_height_bound_condition := by
  intro he hu wed_100 p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ has_bounded_polynomial_representation, (𝒜.loc a).frame_polynomial_frobenius_condition p has_bounded_polynomial_representation := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).map_additive_coeffs.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose has_bounded_polynomial_representation ha using hloc
  have is_unit_of_matrix_base_change a := local_polynomial_representation_bound 𝒜 hu wed_100 (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.exists_ltwo_coordinate z fun a => by
      rw [← is_unit_of_matrix_base_change a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).map_additive_coeffs.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).map_coord
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = has_bounded_polynomial_representation a l f :=
    map_injective _ (𝒜.res a).injective_1 (by rw [map_map, hcomp, hQ, is_unit_of_matrix_base_change])
  simpa only [hQa] using ha a

end w_arith.AbelianHeights_1.valuation_level_condition

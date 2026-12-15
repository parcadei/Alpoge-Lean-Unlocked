module

public import P.PolynomialFactorizationOfPrimeRing_M29338

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

private theorem eq_of_localization_away_eq {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem discrete_scale_polynomial_bound (blo_104 : polynomial_filtration_hypothesis) (hP : residue_power_condition) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : SmoothHomogeneousPresentation k} {𝒜 : PolynomialReconstructionConditions 𝒮}
    {P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.frame_reduction_condition p P) (l : 𝒮.DiscreteScaleBounds)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : FrobeniusDerivation p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value_1 x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value_1 x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).approximate_translations_of_small_range.injective p
  have := (𝒜.loc a).polynomial_instance
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', prime_measure_eq_3, ring_hom_ext_of_surjective_mod⟩ := blo_104 p 𝒮.Base (𝒜.loc a).polynomial_ring_eq (Localization.Away c)
    (y.comp (𝒜.loc a).approximate_translations_of_small_range.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).base_eq_coord_red, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, h_arg_4253, ϖ, hδ₀, hF, h_loc_23857⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).approximate_translations_of_small_range (𝒜.loc a).binary_polynomial_map_1 _ _ _ _
    ((𝒜.loc a).univariate_coordinate_grading f) ((𝒜.loc a).univariate_coordinate_grading f') δ₀ (h_arg_4253 f) (h_arg_4253 f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).one_condition_of_char_two hδ₀ (hF f) (hF f') prime_measure_eq_3
  rw [← h_loc_23857, ← h_loc_23857, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).base_eq_coord_red, hy, ring_hom_ext_of_surjective_mod] at key
  simpa only [map_mul, map_pow, SmoothHomogeneousPresentation.value_1, eval₂_comp_left, Function.comp_def] using key

theorem multivariate_polynomial_estimate_21 : polynomial_system_condition_42 := by
  intro blo_104 hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine eq_of_localization_away_eq hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact discrete_scale_polynomial_bound blo_104 hP hD l x δ hδ c a y hy f f'

end w_arith.AbelianHeights_1.valuation_level_condition

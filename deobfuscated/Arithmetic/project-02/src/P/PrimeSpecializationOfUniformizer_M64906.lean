import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace uniformity_hypothesis_holds
open PolynomialLinearAlgebra_1 KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem transcendental_of_order_one_1 {F : Type} [Field F] (C : SmoothCurve_1 F) (hc : valuation_center_condition)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem valuation_growth_of_transcendental {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (g : ValuationGrowthHypotheses)
    (t : C.field) (ht : Transcendental F t) : valuation_tuple_condition F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.finite_index_condition_42 F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem prime_specialization_of_uniformizer (g : ValuationGrowthHypotheses) (com_124 : archimedean_bound_condition_3) (mp : absolute_value_comparison_3) (exists_uniform_valuation_bound_of_is_algebraic : valuation_extension_condition_2)
    (zero_free_polydisc_iff_ring_bifiltration : global_place_condition_2) : sharp_mordell_conjecture_4 := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.valuation_field_data F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((zero_free_polydisc_iff_ring_bifiltration F C x j hj).1 t).2 ht, transcendental_of_order_one_1 C g.field_algebra_condition_3 j t ht⟩
  have hsep := valuation_growth_of_transcendental C g t ht
  have hp := exists_uniform_valuation_bound_of_is_algebraic F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.finite_index_condition_42 F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have ten_101 : exists_joint_modular_model F m (D F C.field t') = d ^ m • exists_joint_modular_model F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [ten_101, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, com_124 F C.field hw σ m t t' s' d hm ht hd.symm]

end uniformity_hypothesis_holds

theorem uniformity_hypothesis_holds : uniformity_hypothesis_3 := uniformity_hypothesis_holds.prime_specialization_of_uniformizer

end w_arith.SmoothCurve_1

import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_specialization_condition_holds

theorem regular_on_iff_valuation_lt_one (b : SlopeComparisonHypotheses) (wed_100 : witt_growth_condition) {F : Type} [Field F] (C : SmoothCurve_1 F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, regular_at_point y f) ↔ ∀ Q ∈ valuations_centered_on Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.dedekind_domain_data_1 F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((wed_100 F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((wed_100 F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end field_specialization_condition_holds

theorem field_specialization_condition_holds : field_specialization_condition := by
  intro b h_le_7493 h_loc_6447 h_loc_22129 h_arg_491 wed_100 h_arg_3608 h_arg_8072 F _ _ P w O hO
  obtain ⟨h_mem_1663, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have h_le_1328 : ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ valuations_centered_on (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a period_pairing_add_left_1
      rw [hI f a period_pairing_add_left_1]
      exact field_specialization_condition_holds.regular_on_iff_valuation_lt_one b wed_100 P.C _ f
    constructor
    · intro hG
      exact h_le_7493 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry w O j hO hgen hj.1 _ I h_le_1328 (h_arg_3608 F P w O j hO hj hG)
    · intro hD
      exact h_arg_8072 F P w O j hO hj (h_loc_6447 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry w O j hO hgen hj.1 hg _ I h_le_1328 hD)
  · obtain ⟨hu, h_loc_24253, h_monic_17, height_ratio_le⟩ := hP
    obtain ⟨j, hj⟩ := (b.valuation_field_data F P.C).1 P.x
    have h_loc_11950 : (j u).order < 0 := by
      by_contra h
      exact h_loc_24253 ((hj.2 u).1 (not_lt.1 h))
    have trace_bound_of_entry_bounds : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := h_mem_1663.2 u halg
      apply h_loc_24253
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : rational_bivariate_degree_condition F P.C.field 0 := ((h_loc_22129 F P.C.field).1 u trace_bound_of_entry_bounds hu).1
    have hg0 : P.C.prime_matrix_condition_of_siegel_geometry = 0 := by
      have e1 := ((b.algebra_extension_condition F P.C.field).1 _).1 hgen
      have e2 := ((b.algebra_extension_condition F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have h_loc_1055 : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ valuations_centered_on (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (height_ratio_le p).trans (field_specialization_condition_holds.regular_on_iff_valuation_lt_one b wed_100 P.C _ _)
    rw [← h_arg_491 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry w O j hO hgen hj.1 hg0 _ u f hu h_loc_11950 h_monic_17 h_loc_1055]
    exact ⟨h_arg_3608 F P w O j hO hj, h_arg_8072 F P w O j hO hj⟩

end w_arith.SmoothCurve_1

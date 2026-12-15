import P.CommonFormallyEtaleHypersurfaceChart_M76733

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.PolynomialSpans

open IntermediateField

theorem transcendence_degree_eq_one (k F : Type) [Field k] [Field F] [Algebra k F] [h : IsCurveFunctionField k F] :
    Algebra.trdeg k F = 1 := by
  obtain ⟨x, hx, hfin⟩ := h.group_scheme_of_fiber_conditions
  have hind : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hb : IsTranscendenceBasis k (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const]
    exact Algebra.IsAlgebraic.of_finite _ _
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem generating_field_base_change_of_injective {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [h : IsCurveFunctionField Ω F]
    (i : Ω →+* Ω) (j : F →+* F) (hj : Function.Surjective j)
    (hc : ∀ a, j (algebraMap Ω F a) = algebraMap Ω F (i a)) : GeneratingFieldBaseChange i j := by
  refine ⟨hc, ?_, ?_⟩
  · rw [hj.range_eq, IntermediateField.adjoin_univ]
  · obtain ⟨x, hx, -⟩ := h.group_scheme_of_fiber_conditions
    obtain ⟨y, rfl⟩ := hj x
    exact ⟨y, hx⟩

theorem is_algebraic_of_intermediate_field_subset {K W : Type} [Field K] [Field W] [Algebra K W]
    {E E' : IntermediateField K W} (h : E ≤ E') {x : W} (hx : IsAlgebraic E x) :
    IsAlgebraic E' x := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' W := .of_algebraMap_eq fun _ => rfl
  exact hx.extendScalars (IntermediateField.inclusion h).toRingHom.injective

theorem is_algebraic_map_of_maps_to {K W W' : Type} [Field K] [Field W] [Field W'] [Algebra K W] [Algebra K W']
    (e : W →+* W') {E : IntermediateField K W} {E' : IntermediateField K W'}
    (hE : ∀ x ∈ E, e x ∈ E') {w : W} (hw : IsAlgebraic E w) : IsAlgebraic E' (e w) := by
  obtain ⟨p, hp, hlo_148⟩ := hw
  let ψ : E →+* E' := (e.comp (algebraMap E W)).codRestrict E' fun x => hE x x.2
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp, ?_⟩
  have hc : (algebraMap E' W').comp ψ = e.comp (algebraMap E W) := by ext; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hlo_148, map_zero]

theorem adjoin_preimage_eq_top {K W : Type} [Field K] [Field W] [Algebra K W] (S : Set W) :
    adjoin K (((↑) : adjoin K S → W) ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hm : y ∈ (adjoin K (((↑) : adjoin K S → W) ⁻¹' S)).map (adjoin K S).val := by
    have hs : (adjoin K S).val '' (((↑) : adjoin K S → W) ⁻¹' S) = S := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, subset_adjoin K S hx⟩, hx, rfl⟩
    rwa [IntermediateField.adjoin_map, hs]
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp hm
  rwa [show z = ⟨y, hy⟩ from Subtype.ext hzy] at hz

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.PolynomialSpans

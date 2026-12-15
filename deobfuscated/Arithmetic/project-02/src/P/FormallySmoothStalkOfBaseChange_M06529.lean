import P.BoundedLatticePairsOfMem_M14448
import P.ExistsChartForParameterFiber_M23476

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bmy_condition_of_geometric_and_dedekind_hyps

open CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits

theorem formally_smooth_stalk_of_base_change {X Y S T : Scheme.{0}} {p : Y ⟶ X} {g : Y ⟶ T} {f : X ⟶ S} {o : T ⟶ S}
    [LocallyOfFinitePresentation f] (H : IsPullback p g f o) (y : Y) (h : (f.stalkMap (p y)).hom.FormallySmooth) :
    (g.stalkMap y).hom.FormallySmooth := by
  have : LocallyOfFinitePresentation g := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) H ‹_›
  have h1 : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    simp
  have h2 : Smooth (pullback.snd f.smoothLocus.ι p ≫ g) := MorphismProperty.of_isPullback (P := @Smooth)
    ((IsPullback.of_hasPullback f.smoothLocus.ι p).paste_vert H) h1
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq] at h2
  obtain ⟨w, -, rfl⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.smoothLocus.ι) (g := p) ⟨p y, h⟩ y rfl
  exact h2.ge (Set.mem_univ w)

theorem forward (hN : geometric_inequality_condition) (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurve_1 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳)
    (h : IntegralProjectiveFamily C f i) : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A))
      (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ section_condition_at (Limits.pullback.snd f o) y 0 := by
  intro k _ _ o y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective o
  have H := IsPullback.of_hasPullback f (Spec.map φ)
  have := h.proper
  have : LocallyOfFinitePresentation f := inferInstance
  refine (em _).imp (formally_smooth_stalk_of_base_change H y) fun hy => ?_
  obtain ⟨h1, h2⟩ := (hN E A C 𝒳 f i h).1 (pullback.fst f (Spec.map φ) y)
  obtain ⟨m, hm⟩ := h1.mp hy
  have h0 := (h2 m hm).1
  obtain ⟨π, h3, -, h4⟩ := hm
  have h5 := valuation_property_of_dedekind.prime_ideal_extension_step φ.hom _ H y h4
  rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply] at h3
  have abv_100 : φ.hom π = 0 := by
    have h7 : φ.hom π ∈ (pullback.snd f (Spec.map φ) y).asIdeal := h3
    exact (@Ideal.eq_bot_of_prime k _ _ (pullback.snd f (Spec.map φ) y).isPrime).le h7
  rwa [map_pow, abv_100, zero_pow h0.ne'] at h5

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bmy_condition_of_geometric_and_dedekind_hyps

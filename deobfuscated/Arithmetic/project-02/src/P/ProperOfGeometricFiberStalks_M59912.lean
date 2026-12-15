import P.ValuativeRankOneBounds_M39261

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bmy_condition_of_geometric_and_dedekind_hyps
open CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits
open scoped TensorProduct

theorem pullback_snd_point_property {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ section_condition_at (Limits.pullback.snd f o) y 0)
    {B : Type} [CommRing B] [Algebra A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] (q : Ideal (k ⊗[A] B))
    (hq : q.IsPrime) : ValuativeRankOneBounds k q := by
  obtain ⟨j, _, hj, -⟩ := local_sq_error_cutoff_estimate (IsPullback.of_hasPullback f (spec (algebraMap A k))) a ha
  exact affine_chart_of_stalk_condition _ j hj ⟨q, hq⟩ (h k _ _)

theorem proper_of_geometric_fiber_stalks {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [IsProper f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ section_condition_at (Limits.pullback.snd f o) y 0) :
    GeometricallyReduced f := by
  refine reduced_tensor_of_spec_map f fun B _ _ a _ ha K _ _ => ?_
  have := is_reduced_of_valuative_bounds (pullback_snd_point_property f h a ha (AlgebraicClosure K))
  have := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange A K (AlgebraicClosure K) (AlgebraicClosure K) B).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K))
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (AlgebraicClosure K)).injective)

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bmy_condition_of_geometric_and_dedekind_hyps

import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuationProlongation_1

theorem point_ext_of_affine_germs {K : Type} [Field K] {C : SmoothCurve_1 K} {x y : C.FieldValuedPoint} (h : x.exists_balanced_affine_rescaling = y.exists_balanced_affine_rescaling) : x = y := by
  obtain ⟨e, he⟩ := bound_index.adapted_family_of_theta_relations K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem rational_functions_take_values_comp_spec {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : rational_functions_take_values q s a) :
    rational_functions_take_values (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((bound_index.dedekind_integrality X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end ValuationProlongation_1
open ValuationProlongation_1

theorem invariant_pair_of_bounded_absolute_value (_h : BoundedAbsoluteValueData) : InvariantPairHypotheses := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, int_109, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (bound_index.sharp_mordell_conjecture_holds_3 F K P.C).2 C p hp
  have one : ∀ y : C.FieldValuedPoint, p y.exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling → y = c P.x := fun y hy =>
    point_ext_of_affine_germs (show y.exists_balanced_affine_rescaling ∈ ({(c P.x).exists_balanced_affine_rescaling} : Set C.X) from hc P.x ▸ hy)
  have ex : x = finiteness_condition_holds_1.base_change_curve_point hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', finiteness_condition_holds_1.rescaling_preserved_by_extension hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, int_109, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ rational_functions_take_values_comp_spec _ ha
  · exact xj ▸ rational_functions_take_values_comp_spec _ hb

end w_arith.UniformTestBounds.separates_subsets

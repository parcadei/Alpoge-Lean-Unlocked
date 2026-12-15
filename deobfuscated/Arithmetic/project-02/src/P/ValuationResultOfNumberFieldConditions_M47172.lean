import P.Bounded_M94421
import P.TendstoOfFlatValuationTransfer_M27544

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

theorem valuation_result_of_number_field_conditions (_ : NumberFieldValuationConditions) : finite_place_hypothesis_1 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc Φ d δ S hδ
  obtain ⟨p, hp⟩ := arithmetic_geometry_criterion bound_index Φ.toSchemeFamilyOverRationals 𝒰 E K e (fun k => (S k).p) he
  obtain ⟨q, hq⟩ := arithmetic_geometry_criterion bound_index Φ.toSchemeFamilyOverRationals 𝒰 L Ω ℓ (fun k => (S k).q) hl
  refine ⟨⟨q, p, fun i => ℓ fun k => (S k).A i, fun i => ℓ fun k => (S k).B i,
    number_field_geometry_tests bound_index _ 𝒰 E K e _ he L Ω ℓ _ _ _ _ q hl hc (fun k => (S k).base) hp hq,
    (hq.1 ⟨_, (bound_index.finite_field_condition_3 _).1⟩).2 (.of_forall fun k => (S k).smooth),
    (hq.1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).2 (.of_forall fun k => (S k).off),
    GeometricExtension.local_factor_congruence hl fun k => (S k).a_ne_zero_1, GeometricExtension.local_factor_congruence hl fun k => (S k).ideal_finset_identity, ?_⟩, hq, fun _ => rfl, fun _ => rfl⟩
  intro u f g f' a b i j s v1 v2 v3
  obtain ⟨f', rfl⟩ := hl.1 f'
  obtain ⟨a, rfl⟩ := hl.1 a
  obtain ⟨b, rfl⟩ := hl.1 b
  simp only [hδ, ← map_mul, ← map_pow]
  refine (GeometricExtension.normalized_polynomial_eq_iff hl).2 ?_
  filter_upwards [(hq.2 _ _).1 v1, (hq.2 _ _).1 v2, (hq.2 _ _).1 v3] with k a1 a2 a3
  exact (S k).cross u f g _ _ _ i j s a1 a2 a3

end w_arith.UniformTestBounds.separates_subsets

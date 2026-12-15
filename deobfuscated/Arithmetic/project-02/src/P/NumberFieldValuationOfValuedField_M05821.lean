import P.Bounded_M94421
import P.TendstoOfFlatValuationTransfer_M27544

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

theorem number_field_valuation_of_valued_field (_ : ValuedFieldHypotheses) : ultraproduct_derivation_extension := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc d
  obtain ⟨δ, hδ⟩ : ∃ δ : Ω → Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k) :=
    ⟨fun z => ℓ fun k => d k (Function.surjInv hl.1 z k), fun w => (GeometricExtension.normalized_polynomial_eq_iff hl).2
      (((GeometricExtension.normalized_polynomial_eq_iff hl).1 (Function.surjInv_eq hl.1 (ℓ w))).mono fun k h => by simp only [h])⟩
  refine ⟨Derivation.mk' ⟨⟨δ, fun a b => ?_⟩, fun c a => ?_⟩ fun a b => ?_, hδ⟩
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨b, rfl⟩ := hl.1 b
    rw [← map_add, hδ, hδ, hδ, ← map_add]
    exact congrArg ℓ (funext fun k => map_add (d k) _ _)
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨c, rfl⟩ := he.1 c
    simp only [Algebra.smul_def, RingHom.id_apply, hc, ← map_mul, hδ]
    exact congrArg ℓ (funext fun k => by simp [← Algebra.smul_def])
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨b, rfl⟩ := hl.1 b
    change δ _ = _ * δ _ + _ * δ _
    simp only [← map_mul, hδ, ← map_add]
    exact congrArg ℓ (funext fun k => by simp)

end w_arith.UniformTestBounds.separates_subsets

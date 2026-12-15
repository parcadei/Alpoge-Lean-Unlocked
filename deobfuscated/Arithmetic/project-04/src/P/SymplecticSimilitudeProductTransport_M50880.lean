import P.DefinableCoordinateBounds_M63038
import P.FiniteTypeOfOpenFiberPoint_M67452
set_option autoImplicit false
namespace UniformPoints_1.ValuedFieldExtensions_4.S
open MvPolynomial

theorem symplectic_similitude_product_transport (uniform_mv_polynomial_condition : UniformPoints_1.S.intermediate_polynomial_principle) (exists_injective_aeval_in_adjoin : UniformPoints_1.subst_hom_valuation_extension) : UniformPoints_1.S.square_corner_polynomial_hypothesis := by
  intro k _ _ _ ι _ δ T d
  have e : ∀ g : MvPolynomial ι k, aeval (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g = algebraMap _ _ g := fun g =>
    (aeval_algebraMap_apply _ X g).trans (congrArg _ (aeval_X_left_apply g))
  refine encard_le_of_finset_card_le fun P h => prime_specialization_of_uniformizer (K := FractionRing (MvPolynomial ι k)) (fun g a b => ?_) (fun T => (exists_injective_aeval_in_adjoin k _ T fun t => algebraMap _ _ t.1).imp fun _ a => a.2.imp fun _ b =>
    ⟨b.1, b.2.1, b.2.2.2⟩) d P fun x m => h m
  have := uniform_mv_polynomial_condition k _ ι (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g δ (eq_top_iff.2 fun z _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨p, q, by rw [e, e]⟩) a
  rw [funext fun i => e (g i)] at this
  exact this b
end UniformPoints_1.ValuedFieldExtensions_4.S

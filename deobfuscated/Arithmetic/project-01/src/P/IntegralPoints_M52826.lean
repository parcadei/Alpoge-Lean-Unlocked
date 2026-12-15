import P.WittCoordinateLift_M60296

set_option autoImplicit false
namespace root_coordinate_subspace
open IntermediateField UniformBounds_1 Set

def Integral (k : Type) {Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (b : β → Ω) (J : Set ι) (y : ι → Ω) : Prop :=
  ∀ O : ValuationSubring Ω, IsDiscreteValuationRing O → (∀ c : k, algebraMap k Ω c ∈ O) → (∀ i, b i ∈ O) → uniform_polynomial_criterion J O.valuation y
def IntegralPoints_1 : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG →
  ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω), (∃ j ∈ J, x j ≠ 0) → coordinate_subset_condition Ω J x →
    (∀ G : Finset R, ∃ p : R → Ω, WittCoordinateLift Ω G p ∧ Integral k b J (p ∘ x)) → ∃ K : IntermediateField k R, K.FG ∧ adjoin Ω (K : Set R) = ⊤ ∧
      Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, WittCoordinateLift Ω G p → Integral k b J (p ∘ x) → p a ∈ range (algebraMap k Ω)

end root_coordinate_subspace

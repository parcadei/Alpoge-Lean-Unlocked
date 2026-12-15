import P.SeparatingFormFamily_M24717

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.GeneralPosition_1
open MvPolynomial IntermediateField DynamicalSetting_1 GT

def Bounded_1 : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  GeometricReductionHypotheses k K → GeneralType_1 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', Regular_1 D m g ∧ Regular_1 D m g' ∧ a = g / g'} = ⊤
def Lang_1 : Prop := Uniformly_1 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 B Z ∧ ∀ e, ¬ Dominates_1 e Z

end UniformBounds_1.GeneralPosition_1

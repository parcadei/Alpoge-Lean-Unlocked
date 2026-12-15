import P.SeparatingFormFamily_M91941

set_option autoImplicit false
namespace UniformPoints_1
open IntermediateField GT

def ExplicitConstantsForm_1 : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds_1.GeometricReductionHypotheses k K → GeneralType_1 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular_1 D m g ∧ Regular_1 D m g' ∧ a = g / g'} = ⊤
end UniformPoints_1

import P.SeparatingFormFamily_M91941

set_option autoImplicit false
namespace UniformBounds_1
open GT

def intermediate_field_count_bound : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | GeneralType_1 k W}.Finite
def PrimitiveElementPresentation : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → GeneralType_1 k W → Finite (W →ₐ[k] K)

end UniformBounds_1

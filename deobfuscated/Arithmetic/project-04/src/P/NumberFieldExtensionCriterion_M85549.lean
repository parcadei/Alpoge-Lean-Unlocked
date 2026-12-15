module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

theorem number_field_extension_criterion_8 : dedekind_local_bound_condition := fun _ _ _ =>
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

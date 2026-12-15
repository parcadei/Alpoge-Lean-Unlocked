import P.RatFuncDerivationSelf_M08153

section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace ExplicitBounds_1.plane_coordinate_type

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [Mie_100 k F] in
open Classical in
def prime_progression (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [Mie_100 k F] in
def field_shift (x h : F) : F := prime_progression p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end ExplicitBounds_1.plane_coordinate_type

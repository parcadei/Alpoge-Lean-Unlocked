import P.AlgebraicRelationOfCofiniteSpecializat_M74626

set_option autoImplicit false
namespace finite_scale_index.extended_lie_algebra
def algebra_expression_condition : Prop := uniform_analytic_principle fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), val_166 p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end finite_scale_index.extended_lie_algebra

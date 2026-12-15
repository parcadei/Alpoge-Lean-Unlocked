import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_on_naturals

def indexed_algebra_family (F ι : Type) [Field F] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)] :
    Type := {i : ι // ∃ C : SmoothCurve_1 F, Nonempty (C.field ≃ₐ[F] K i)}

end field_condition_on_naturals

theorem field_condition_on_naturals : field_embedding_condition_7 := by
  intro hB F ι _ _ K _ _
  let A := field_condition_on_naturals.indexed_algebra_family F ι K
  have : Finite A := Subtype.finite
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  refine ⟨Nat.card A, fun j => Classical.choose (e.symm j).2, ?_, ?_⟩
  · exact Finite.card_subtype_le _
  · intro C' i ⟨f⟩
    let x : A := ⟨i, C', ⟨f⟩⟩
    refine ⟨e x, ?_⟩
    have hy : e.symm (e x) = x := e.symm_apply_apply x
    show C'.uniform_curve_point_bound (Classical.choose (e.symm (e x)).2)
    generalize e.symm (e x) = y at hy ⊢
    subst hy
    obtain ⟨g⟩ := Classical.choose_spec x.2
    exact (hB F C' _).2 ⟨f.trans g.symm⟩

end w_arith.SmoothCurve_1

module
public import P.GaloisActionMemRange_M20275

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem traceless_matrix_nonsplit_condition {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W} (he : torsion_basis_condition_1 W p e)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (trace_bound_of_entry_bounds : J.trace = 0) (blo_104 : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0)
    (h : ∀ g ∈ (torsion_galois_representation_2 he).range, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) :
    weierstrass_reduction_condition_at_nat W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [trace_transpose]; exact trace_bound_of_entry_bounds, fun a => by rw [det_transpose]; exact blo_104 a⟩,
    fun σ => ?_⟩
  have key : ∀ a b, galois_action_on_points W σ (e a) = e b →
      b = (torsion_galois_representation_2 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ a := fun a b hab =>
    he.1 (hab.symm.trans (torsion_representation_apply he σ a))
  rcases h _ (MonoidHom.mem_range.mpr ⟨σ, rfl⟩) with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, torsion_representation_apply he, mulVec_mulVec, hc,
      ← mulVec_mulVec]
    simp
  · refine ⟨-1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, torsion_representation_apply he, mulVec_mulVec, hc,
      neg_mulVec, ← mulVec_mulVec, map_neg]
    simp

end Corollaries_1.SubspaceDegree

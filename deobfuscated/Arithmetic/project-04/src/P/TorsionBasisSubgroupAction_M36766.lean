module
public import P.ExistsIntermediateFieldOfFixingSubgrou_M89596
public import P.GaloisFixedOfCoordinatesFixed_M80843
public import P.MapBaseChangeClosure_M69701

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem torsion_basis_subgroup_action {B : ℕ → ℕ} (hB : elliptic_bound_condition B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : weierstrass_curve_condition_1 W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W} (he : torsion_basis_condition_1 W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (torsion_galois_representation_2 he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := exists_finite_torsion_fixing_field he
  have h_mem_1776 : E.fixingSubgroup ≤ H.comap (torsion_galois_representation_2 he) := fun σ hσ => by
    have h1 : torsion_galois_representation_2 he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', h_arg_3690, h_lt_600, h_arg_5573⟩ := exists_intermediate_field_of_fixing_subgroup E _ h_mem_1776
  have h_loc_17970 : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime h_loc_17970 wed_100
  have hstab : ∀ σ ∈ F'.fixingSubgroup, galois_action_on_points W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (h_arg_5573 hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [torsion_representation_apply he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := torsion_point_field_descent hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ h_lt_600) hm)
  rwa [hT] at key

end Corollaries_1.SubspaceDegree

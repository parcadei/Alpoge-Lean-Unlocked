module
public import P.ExistsPointOfLocalFactors_M09727
public import P.TorsionStabilizerBound_M41105

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem prescribed_local_factors_bound {B : ℕ → ℕ} (hB : elliptic_bound_condition B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_le_5730 : PrescribedLocalFactors X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, PrescribedLocalFactors X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, h_loc_11950, hstab⟩ := exists_point_of_local_factors f hΔ a b h_le_5730 hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast h_loc_11950 ▸ hlt
  set local_bracket_compatibility : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set padic_matrix_set_transform : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := local_bracket_compatibility ⊔ padic_matrix_set_transform
  have h_iff_13 : ∀ y, a y ∈ K := fun y => le_sup_left (a := local_bracket_compatibility) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_loc_15134 : ∀ y, b y ∈ K := fun y => le_sup_right (b := padic_matrix_set_transform) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_le_1245 : finrank ℚ local_bracket_compatibility = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have h_loc_15222 : finrank ℚ padic_matrix_set_transform = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have exists_weighted_homogeneous_monic_relation : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le local_bracket_compatibility padic_matrix_set_transform).trans ?_
    rw [h_le_1245, h_loc_15222]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K h_iff_13
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := torsion_stabilizer_bound hB hΔ commute_adjoin_of_commute_pow (f.ι.comp a) f' κ hf exists_weighted_homogeneous_monic_relation P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, h_iff_13 y⟩) (fun y => hτ ⟨b y, h_loc_15134 y⟩)
  rw [← h_loc_11950]
  exact_mod_cast hbound

end Corollaries_1.SubspaceDegree

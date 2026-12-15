module
public import P.FramePeriodPairEquivariance_M08695
public import P.TorsionStabilizerBound_M41105
public import P.ExistsTorsionPointHom_M11482

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem exists_galois_lift (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem period_data_galois_compatibility (f : Frame W p L) (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : is_period_pair (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (h_le_4309 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_of_tau (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      map_affine_points_1 (τ : ℂ →+* ℂ) h (weierstrass_uniformization_point (W.map (f.ι.comp a)) Λ (c * scaled_period_vector p v (f.τ a))) =
        weierstrass_uniformization_point (W.map (f.ι.comp a)) Λ (c * scaled_period_vector p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (h_le_6791 : is_period_pair (W.map (f.ι.comp b)) Λ)
      (h_arg_551 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_of_tau (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        map_affine_points_1 (τ : ℂ →+* ℂ) h₂
            (weierstrass_uniformization_point (W.map (f.ι.comp a)) Λ (c * scaled_period_vector p v (f.τ a))) =
          weierstrass_uniformization_point (W.map (f.ι.comp b)) Λ (c * scaled_period_vector p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl h_le_6791 h_arg_551 h₂
    exact frame_period_pair_equivariance f hj hj' hp s a τ hτ hΛ hc h_le_4309 h_le_6791 hc h_arg_551 h₂
  exact key a hsa hΛ h_le_4309 h

theorem torsion_action_of_fixes_embedding {B : ℕ → ℕ} (hB : elliptic_bound_condition B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ is_scalar_matrix (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.exists_galois_extension_of_solution
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, h_le_4309⟩ := exists_lattice_homothety f hΔ a
  obtain ⟨e, ⟨he, -⟩, exi_115⟩ := exists_torsion_point_hom (f.τ a) p hΛ hc h_le_4309
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine torsion_stabilizer_bound hB hΔ commute_adjoin_of_commute_pow (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h h_loc_21611
  obtain ⟨s, hs⟩ := exists_galois_lift f.exists_galois_extension_of_solution f.ι τ
  have h_le_8393 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (h_loc_21611 ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s h_le_8393
  obtain ⟨ε, -, hε⟩ := period_data_galois_compatibility f hj hj' hp s a hsa τ hs hΛ hc h_le_4309 h
  have h1 := hε (Pi.single 0 1)
  rw [← exi_115, ← exi_115] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end Corollaries_1.SubspaceDegree

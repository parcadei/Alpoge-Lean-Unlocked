module
public import P.TorsionCongruenceTransport_M91382
public import P.EqScalarAddSmulIffEntries_M05836
public import P.EqZeroOfSmallNormRelation_M28826

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem period_endomorphism_constraint (hF : sharp_szpiro_conjecture_3) (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) (hp : 3 ≤ p) (he₁ : torsion_basis_condition W₁ p e₁)
    (he₂ : torsion_basis_condition W₂ p e₂) {ω : ℂ} (h_loc_1216 : ω ∈ root_relation_subgroup L₁ L₁)
    {h_arg_3200 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_arg_14026 : ∀ z, h_arg_3200 (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₁ L₁ (ω * z))
    (hV : ∀ β ∈ root_relation_subgroup L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, torsion_map_matrix e₁ e₂ Ψ = a • 1 + b • torsion_map_matrix e₁ e₁ h_arg_3200)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (h_loc_23833 : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ root_relation_subgroup L₁ L₂) (h_arg_8225 : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = u * β) : ∀ β ∈ root_relation_subgroup L₁ L₂, τ β = β := by
  classical
  set R := torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁)
  set N := torsion_map_matrix e₁ e₁ h_arg_3200
  have h_mem_710 : Commute R N := by
    have h := torsion_congruence_transport hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) h_loc_1216 h_arg_14026
      (h_loc_7724 := h_arg_3200) (by simpa [h_loc_23833] using h_arg_14026)
    exact h.symm
  have h_loc_7275 : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply map_affine_points_injective (τ : ℂ →+* ℂ) hτ₁
    rw [← torsion_map_matrix_apply he₁, ← torsion_map_matrix_apply he₁, hab]
  have key : ∀ β ∈ root_relation_subgroup L₁ L₂, (τ β - β) / p ∈ root_relation_subgroup L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := exists_point_hom_of_lattice_map hF hL₁ hL₂ hβ'
    obtain ⟨h_loc_7724, h_loc_20096⟩ := exists_point_hom_of_lattice_map hF hL₁ hL₂
      (lattice_map_galois_stable (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := torsion_congruence_transport hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ h_loc_20096
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (torsion_map_matrix e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (h_mem_710.smul_right b)
    have hM : torsion_map_matrix e₁ e₂ h_loc_7724 = torsion_map_matrix e₁ e₂ Ψ :=
      h_loc_7275.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (h_loc_7724 - Ψ) (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, h_loc_20096, sub_mul]
      exact (map_sub (uniformization_hom hF hL₂) _ _).symm
    refine (vanishes_on_basis_iff_period_ratio hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← torsion_map_matrix_apply he₂, ← torsion_map_matrix_apply he₂, hM,
      sub_self]
  have hu1 : u = 1 := period_multiplier_eq_one hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ h_arg_8225
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end Corollaries_1

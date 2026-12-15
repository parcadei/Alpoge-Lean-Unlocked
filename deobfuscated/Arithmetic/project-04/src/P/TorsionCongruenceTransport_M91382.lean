module
public import P.TorsionMapMatrixApply_M98977
public import P.PeriodLatticeMapConjugation_M69482

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem vanishes_on_basis_iff_period_ratio (hF : sharp_szpiro_conjecture_3) (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) (he₁ : torsion_basis_condition W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ root_relation_subgroup L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have aeval_smul_of_homogeneous_2 : ∀ z, p • weierstrass_uniformization_point W₁ L₁ z = weierstrass_uniformization_point W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (uniformization_hom hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • weierstrass_uniformization_point W₁ L₁ (ω / p) = 0 := by
      rw [aeval_smul_of_homogeneous_2, mul_div_cancel₀ _ hp0]
      exact (eq_zero_iff_mem_lattice hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, eq_zero_iff_mem_lattice hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := uniformization_surjective hF hL₁ (e₁ a)
    rw [← hz, aeval_smul_of_homogeneous_2, eq_zero_iff_mem_lattice hF hL₁] at hT
    rw [← hz, hΨ, eq_zero_iff_mem_lattice hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem torsion_congruence_transport (hF : sharp_szpiro_conjecture_3) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : is_period_pair W₁ L₁) (hL₂ : is_period_pair W₂ L₂)
    (he₁ : torsion_basis_condition W₁ p e₁) (he₂ : torsion_basis_condition W₂ p e₂)
    (hcong : ∀ a b, map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ root_relation_subgroup L₁ L₂)
    {Ψ h_loc_7724 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (β * z))
    (h_loc_20096 : ∀ z, h_loc_7724 (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (τ β * z)) :
    torsion_map_matrix e₁ e₂ h_loc_7724 * torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁) =
      torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁) * torsion_map_matrix e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : torsion_map_matrix e₂ e₂ (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂) =
      torsion_map_matrix e₁ e₁ (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (torsion_map_matrix_apply (e₁ := e₁) he₁
      (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := torsion_map_matrix_apply (e₁ := e₂) he₂ (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂).comp Ψ = h_loc_7724.comp (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (period_lattice_map_conjugation hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ h_loc_20096)
  rw [← torsion_matrix_comp he₁ he₂, ← hcomp, torsion_matrix_comp he₂ he₂, hR]

end Corollaries_1

module
public import P.EqZeroIffMemLattice_M64649

@[expose] public section

namespace Corollaries_1

theorem exists_point_hom_of_lattice_map (hF : sharp_szpiro_conjecture_3) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : is_period_pair W₁ L₁) (hL₂ : is_period_pair W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (a * z) := by
  classical
  have hs := uniformization_surjective hF hL₁
  have key : ∀ z w, weierstrass_uniformization_point W₁ L₁ z = weierstrass_uniformization_point W₁ L₁ w →
      weierstrass_uniformization_point W₂ L₂ (a * z) = weierstrass_uniformization_point W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← eq_zero_iff_mem_lattice hF hL₁]
      have e := weierstrass_map_add hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (eq_zero_iff_mem_lattice hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := weierstrass_map_add hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, weierstrass_uniformization_point W₂ L₂ (a * Function.surjInv hs (weierstrass_uniformization_point W₁ L₁ z)) =
      weierstrass_uniformization_point W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ weierstrass_uniformization_point W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(eq_zero_iff_mem_lattice hF hL₁ 0).2 (zero_mem _), mul_zero,
      (eq_zero_iff_mem_lattice hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← weierstrass_map_add hF hL₁, hΨ, hΨ, hΨ, mul_add, weierstrass_map_add hF hL₂]

end Corollaries_1

module
public import P.NumberFieldBoundOfSzpiro_M75605
public import P.ExistsRingEquivOverCountable_M91246
public import P.LatticeEqOfInvariantsEq_M15992

@[expose] public section

namespace Corollaries_1

theorem curve_condition_of_complex_embedding (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : complex_curve_condition W σ) : weierstrass_curve_condition_1 W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := exists_ring_equiv_over_countable σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := number_field_bound_of_szpiro hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have h_loc_3002 : L₂.lattice = L₁.lattice :=
    lattice_eq_of_invariants_eq (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => h_loc_3002 ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end Corollaries_1

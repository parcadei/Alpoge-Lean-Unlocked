module
public import P.ExistsMatrixWithPrescribedFactor_M17554
public import P.ExistsLatticeHomothety_M13299
public import P.NumberFieldBoundOfSzpiro_M75605
public import P.ExistsRingEquivOverCountable_M91246
public import P.LatticeEqOfInvariantsEq_M15992
public import P.ExistsPeriodEndomorphism_M47382
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem exists_conjugate_prescribed_local_factors (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, PrescribedLocalFactors X (f.τ a) (f.τ b)) :
    ∃ X', PrescribedLocalFactors X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have h_ne_zero_1056 := matrix_factor_ne_zero hX
  have hβ := period_mem_root_relation hX
  obtain ⟨h_arg_8125, coeff_add_2, h_analytic_22, hca, h_mem_977⟩ := exists_lattice_homothety f hΔ a
  obtain ⟨h_le_824, valuation_det_le_of_span, h_loc_16297, hcb, h_loc_13594⟩ := exists_lattice_homothety f hΔ b
  have h_loc_21149 : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : complex_curve_relation (W.map a) (W.map b) f.ι (valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2) := by
    refine ⟨h_arg_8125, h_le_824, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (h_mem_977 z).1 hz
    refine (h_loc_13594 _).2 ⟨matrix_factor X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := exists_ring_equiv_over_countable f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    number_field_bound_of_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 L (W.map a) (W.map b) f.ι _ σ
      (h_loc_21149 a) (h_loc_21149 b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, h_cont_51, hc₁, h_mem_2471⟩ := exists_lattice_homothety f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, h_le_6791, hc₂, h_arg_14301⟩ := exists_lattice_homothety f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    lattice_eq_of_invariants_eq (hM₁.1.trans h_cont_51.1.symm) (hM₁.2.trans h_cont_51.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    lattice_eq_of_invariants_eq (hM₂.1.trans h_le_6791.1.symm) (hM₂.2.trans h_le_6791.2.symm)
  set α := σ (valuation_det_le_of_span * matrix_factor X (f.τ a) / coeff_add_2)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb h_ne_zero_1056) hca)
  have hγ : α * c₁ / c₂ ∈ root_relation_subgroup (period_pair_of_tau (f.τ ((s : L →+* L).comp a)))
      (period_pair_of_tau (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (h_mem_2471 _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', h_loc_10146, heq⟩ := (h_arg_14301 _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := exists_matrix_with_prescribed_factor hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end Corollaries_1.SubspaceDegree

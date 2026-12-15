import Mathlib
import P.RootPairingTrichotomy_M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

private lemma eq_zero_of_eval_real_eq_zero (hJ1 : complex_sequence_estimate) {g : ℕ} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g)
    {a : upper_half_plane_relation g ℝ} (ha : a ∈ pp (coordinate_relation_set τ)) (exi_115 : ev τ (a.map ofReal) = 0) : a = 0 := by
  obtain ⟨hcx, -, hinj⟩ := hJ1 g τ hτ
  apply hinj
  set P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ := fromRows τ (1 : WittCoordinateLift g) with hP
  set M := a.map ofReal * P with h_arg_5284
  have hanti : a * coordinate_relation_set τ + coordinate_relation_set τ * a = 0 := by simpa [pp] using ha
  have h_loc_17039 : (coordinate_relation_set τ).map ofReal * a.map ofReal = -(a.map ofReal * (coordinate_relation_set τ).map ofReal) := by
    have h := congrArg ofRealHom.mapMatrix hanti
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have htop : M.toRows₁ = τ * M.toRows₂ := by
    have h : fromCols (1 : WittCoordinateLift g) (-τ) * fromRows M.toRows₁ M.toRows₂ = 0 := by
      rw [fromRows_toRows, h_arg_5284, ← Matrix.mul_assoc]
      exact exi_115
    rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul] at h
    exact sub_eq_zero.mp h
  have hM : M = P * M.toRows₂ := by
    conv_lhs => rw [← fromRows_toRows M, htop]
    rw [hP, fromRows_mul, Matrix.one_mul]
  have h1 : (coordinate_relation_set τ).map ofReal * M = -(I • M) := by
    rw [h_arg_5284, ← Matrix.mul_assoc, h_loc_17039, Matrix.neg_mul, Matrix.mul_assoc, hcx, Matrix.mul_smul]
  have h2 : (coordinate_relation_set τ).map ofReal * M = I • M := by
    calc (coordinate_relation_set τ).map ofReal * M = (coordinate_relation_set τ).map ofReal * (P * M.toRows₂) := by rw [← hM]
      _ = I • (P * M.toRows₂) := by rw [← Matrix.mul_assoc, hcx, Matrix.smul_mul]
      _ = I • M := by rw [← hM]
  have h3 : (2 * I) • M = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

theorem analytic_submodule_continuity : analytic_continuity_of_sequence_estimate := by
  intro hJ1 g τ hτ L E hL hE
  let φ : L →ₗ[ℝ] E :=
    { toFun := fun a => ⟨ev τ ((a : upper_half_plane_relation g ℝ).map ofReal), hE a a.2⟩
      map_add' := fun a b => by
        ext1
        simp [ev, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext1
        have is_unit_of_matrix_base_change : ((c • (a : upper_half_plane_relation g ℝ)).map ofReal) = (c : ℂ) • (a : upper_half_plane_relation g ℝ).map ofReal := by
          ext i j
          simp
        show ev τ (((c • a : L) : upper_half_plane_relation g ℝ).map ofReal) = c • ev τ ((a : upper_half_plane_relation g ℝ).map ofReal)
        rw [Submodule.coe_smul, is_unit_of_matrix_base_change, ev, ev, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul] }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have exi_115 : ev τ ((a : upper_half_plane_relation g ℝ).map ofReal) = 0 := congrArg Subtype.val ha
    exact Subtype.ext (eq_zero_of_eval_real_eq_zero hJ1 hτ (hL a.2) exi_115)
  calc Module.finrank ℝ L ≤ Module.finrank ℝ E := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank ℝ ℂ * Module.finrank ℂ E := (Module.finrank_mul_finrank ℝ ℂ E).symm
    _ = 2 * Module.finrank ℂ E := by rw [Complex.finrank_real_complex]

end SiegelGeometry.holds_for_admissible_forms

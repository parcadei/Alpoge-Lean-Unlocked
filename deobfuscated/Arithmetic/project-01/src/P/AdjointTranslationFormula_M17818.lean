import Mathlib
import P.AdjointGeneratingTriple_M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

theorem adjoint_translation_formula_1 : adjoint_translation_formula := by
  intro g Γ 𝔥 N h_arg_9178 hΓ hN z hz
  set ι : upper_half_plane_relation g ℝ →ₐ[ℝ] upper_half_plane_relation g ℂ := Complex.ofRealAm.mapMatrix
  have h_loc_19153 : ∀ x : upper_half_plane_relation g ℝ, ι x = x.map ofReal := fun x => rfl
  have hgen : ∀ a ∈ N, ∀ b ∈ isi_100 𝔥,
      a.map (Rat.cast : ℚ → ℂ) * b - b * a.map (Rat.cast : ℚ → ℂ) ∈ 𝔥 := by
    intro a ha b hb
    obtain ⟨s, c, hs, hc⟩ := hN a ha
    rw [hc b]
    exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (hΓ γ (hs γ hγ) b hb)
  have hlo_136 : ∀ x ∈ real_span_of_rational_matrices N, ∀ b ∈ isi_100 𝔥, ι x * b - b * ι x ∈ 𝔥 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have hcast : ι (a.map (Rat.cast : ℚ → ℝ)) = a.map (Rat.cast : ℚ → ℂ) := by
        ext i j
        simp [h_loc_19153]
      rw [hcast]
      exact hgen a ha
    | zero =>
      intro b _
      simp
    | add x y _ _ hx hy =>
      intro b hb
      rw [map_add, add_mul, mul_add]
      convert add_mem (hx b hb) (hy b hb) using 1
      abel
    | smul r x _ hx =>
      intro b hb
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ r (hx b hb)
  have h_loc_6445 : ∀ x ∈ real_span_of_rational_matrices N, ι x ∈ isi_100 𝔥 := by
    intro x hx a ha
    exact hlo_136 x hx a fun c hc => h_arg_9178 a ha c hc
  rw [← h_loc_19153]
  unfold exists_uniform_witnesses at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [map_sub, map_mul, map_mul]
    exact hlo_136 x hx _ (h_loc_6445 y hy)
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact add_mem h1 h2
  | smul r _ _ h =>
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ r h

end SiegelGeometry.holds_for_admissible_forms

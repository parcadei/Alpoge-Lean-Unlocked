import P.FgAdjoinAndIsTranscendenceBasis_M42613

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g M : ℕ} {w w' : invariant_forms_submodule g → ℝ} {f f' : invariant_forms_submodule g → ℂ} {n n' a b c : ℤ} {F F' : invariant_forms_submodule g → WittCoordinateLift g} {v : invariant_forms_submodule g}

namespace double_block_equiv

variable (tm : TM)
include tm

theorem auxiliary_polynomial_bounds_pow {D H Ψ : invariant_forms_submodule g → WittCoordinateLift g} (hD : InvolutionPreservingRepresentation (-15) 0 (-1) D) (hH : InvolutionPreservingRepresentation (-14) (-1) (-1) H) (hΨ : InvolutionPreservingRepresentation (-15) 0 0 Ψ) :
    (∀ v ∈ ReductionCompatible g, (1 + D v).det ≠ 0) ∧ ∀ i j, IsTerm (fun _ => 4) fun v : invariant_forms_submodule g =>
      ((fromBlocks 1 (sym v) 0 1 : upper_half_plane_relation g ℂ) * (fromBlocks 1 0 (H v) 1 : upper_half_plane_relation g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : upper_half_plane_relation g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : upper_half_plane_relation g ℂ)) i j := by
  have N := (analytic_constant_lower_bounds g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : InvolutionPreservingRepresentation (-1) 0 0 D) i j
  have A' : InvolutionPreservingRepresentation 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ o153732 g by linarith
  have τ : InvolutionPreservingRepresentation 3 0 1 (sym (g := g)) := .con_101 tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : InvolutionPreservingRepresentation 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, succ_above_approximation _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : InvolutionPreservingRepresentation (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : InvolutionPreservingRepresentation (-10) 0 0 _)
  have U : InvolutionPreservingRepresentation (-10) 0 (-1) _ := τ.mul tm hH
  have H' : InvolutionPreservingRepresentation (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : InvolutionPreservingRepresentation 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : InvolutionPreservingRepresentation 0 0 0 _ := (((τ.mul tm hD.T : InvolutionPreservingRepresentation (-4) 0 0 _).fg_adjoin_and_is_transcendence_basis tm (hΨ.le tm) : InvolutionPreservingRepresentation (-3) 0 0 _).fg_adjoin_and_is_transcendence_basis tm (U.mul tm σ) :
    InvolutionPreservingRepresentation (-2) 0 0 _).add tm ((R.le tm : InvolutionPreservingRepresentation (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : InvolutionPreservingRepresentation 0 0 0 _ := H'.mul tm A'
  have c₄ : InvolutionPreservingRepresentation 0 0 0 _ := (((hD.T.up' tm).le tm : InvolutionPreservingRepresentation (-7) 0 0 _).fg_adjoin_and_is_transcendence_basis tm ((hH.mul tm σ : InvolutionPreservingRepresentation (-9) (-1) 0 _).up' tm) :
    InvolutionPreservingRepresentation (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ ReductionCompatible g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v wed_100 S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v wed_100))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v wed_100 => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v wed_100 (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : WittCoordinateLift g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v wed_100 => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v wed_100 (_ + _), transpose_add, transpose_one]
    noncomm_ring

end double_block_equiv
end PolynomialMatrix_4.P

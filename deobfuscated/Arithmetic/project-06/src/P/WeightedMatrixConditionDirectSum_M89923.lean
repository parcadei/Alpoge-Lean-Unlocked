import P.LastCoordinateIdentity_M25068


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1

namespace PrimeMeasure_18
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem weighted_matrix_condition_direct_sum {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : Sig_100 M}
    (hC : Mri_100.Pai_100 (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.exi_145 else N₁.exi_145))
    {y : M.F} (hk : Mri_100.weighted_witt_matrix_condition (N₁.up ⊞₂ N₂.up) (N₁.exi_145 ⊞₂ N₂.exi_145) y) {c : ℝ} (hF : N₁.local_approximation_bound p D c y) (t : Kˣ) :
    SquareCornerBounds (unit_action_hom (N₁.tor p D t⁻¹) • y) (unit_action_hom (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.exists_cell_measure_of_steps
  have H₁ : SquareIntegrableCellFunction C fun q => q false :=
    ⟨measurable_pi_apply _, ExtendedMeasureBounds.square_integrable_of_level_cells C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : SquareIntegrableCellFunction C fun q => q true :=
    ⟨measurable_pi_apply _, ExtendedMeasureBounds.square_integrable_of_level_cells C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : sig_101 H₁ = N₁ := sig_105 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : sig_101 H₂ = N₂ := sig_105 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (sig_101 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.norm_kronecker_eq_mul _ = C.norm_kronecker_eq_mul _ ⊞₂ C.norm_kronecker_eq_mul _
    rw [← C.second_derivative_add]
    exact congrArg C.norm_kronecker_eq_mul eL
  have exi_145 : (sig_101 (H₁.add H₂)).exi_145 = N₁.exi_145 ⊞₂ N₂.exi_145 := by
    rw [← e₁, ← e₂]
    show C.norm_kronecker_eq_mul _ = C.norm_kronecker_eq_mul _ ⊞₂ C.norm_kronecker_eq_mul _
    rw [← C.second_derivative_add, ← neg_add]
    exact congrArg (fun f => C.norm_kronecker_eq_mul (-f)) eL
  have the_104 : (sig_101 (H₁.add H₂)).weighted_witt_matrix_condition y := by
    show Mri_100.weighted_witt_matrix_condition _ _ y
    rw [up, exi_145]
    exact hk
  have F₀ : (sig_101 (H₁.add H₂)).local_approximation_bound p D 0 y := Sig_100.local_approximation_bound.prime_condition_of_weighted_matrix the_104
  have F₁ : (sig_101 H₁).local_approximation_bound p D c y := e₁ ▸ hF
  have F₂ : (sig_101 H₂).local_approximation_bound p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := transfer_scaling_of_sections H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [loc_108 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : unit_action_hom ((sig_101 (H₁.add H₂)).tor p D t) • y = y :=
    uni_112 fun a => by rw [Sig_100.tor_fst]; exact Sig_100.sta_104 (the_104 a) _
  have mab_100 := torus_product_dist_bound H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at mab_100
  have := mab_100.symm.smul (unit_action_hom (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end PrimeMeasure_18
end w_arith.AllDegreesForm_1.ExactFibreBounds

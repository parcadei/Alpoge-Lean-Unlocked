import P.MemHomogeneousSystem_M78420
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : IsHypersurfacePresentation} {y b : complex_coordinate_condition D.n ℝ} {w : complex_coordinate_condition D.n ℂ}

theorem fixed_iff_complex_eigenvector (h : y ∈ homogeneous_system_of_integral_extension D.L) : D.exi_101 y *ᵥ w = w ↔ D.complex_structure_intertwine y *ᵥ w = I • w := ⟨fun e => by
  have := bounded_lattice_pairs_of_mem.wt (coordinate_condition_of_mem h) (v := w) (hypersurface_evaluation_eq D y ▸ e :)
  rw [corrected_block_apply, smul_mulVec, ← IsHypersurfacePresentation.complex_structure_intertwine] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.complex_structure_intertwine y *ᵥ w, fun e => (projections_of_pos_eigenvector e).2⟩
theorem negative_eigenvector_of_projection_fixed (h : y ∈ homogeneous_system_of_integral_extension D.L) (e : D.pm y *ᵥ w = w) : D.complex_structure_intertwine y *ᵥ w = -I • w := by
  have : corrected_block_apply D.L (block_mem_lie_algebra_iff y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, pm_eq_coordinate_eval, mul_transform_eq_of_cube_eq_self (coordinate_condition_of_mem h)]
  rw [e, corrected_block_apply, smul_mulVec, ← IsHypersurfacePresentation.complex_structure_intertwine] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.complex_structure_intertwine y *ᵥ w
theorem recover_negative_eigenvector_from_real_part (e : D.complex_structure_intertwine y *ᵥ w = -I • w) : subset_polynomial D.L y (fun i => (w i).re) ∧ Lie.hermitian_pairing_eq_twice_norm_sq D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [block_mem_lie_algebra_iff, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, complex_structure_intertwines_adjoint, complex_structure_intertwines_adjoint] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [block_mem_lie_algebra_iff] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [block_mem_lie_algebra_iff] using congrArg im (congrFun e i)
  rw [show (fun i => ((block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v) i).re) = u from funext fun i => by simp [block_mem_lie_algebra_iff], adjoint_condition_iff, Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, a]
  exact ⟨c, rfl⟩

end finite_scale_index.L
